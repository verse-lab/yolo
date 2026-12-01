import SPLean.Extra.Yolo.FastReplay
import SPLean.Extra.Yolo.SymSupport

/-!
# Yolo: proof reconstruction in `SymM`

`apply_script` replays the script recorded by the unverified phase.

* `hsimp.prMode = 0` (classic): every step is a tactic, run with `evalTactic`.
* `hsimp.prMode = 1` (`SymM`): the frequent steps are replayed by constructing the
  proof term directly in `SymM`:
  - the state lists are kept as hash-consed literal lists (`mkAppS*` builders),
  - each step assigns the goal with `lemma args ?newGoal`, where `?newGoal`'s type
    is built directly (no `simp`, no elaborator `isDefEq` on the whole goal;
    the kernel checks the declaration as usual),
  - cancellation uses the split lemma `cancel_r_split` instead of the
    index-based lemma + `simp only [List.eraseIdx]`.
  Every other step (and any fast step whose pattern does not match) falls back
  to `evalTactic` of the recorded tactic.
-/

open Lean Meta Elab Tactic
open Lean.Meta.Sym (SymM)

register_option hsimp.prMode : Nat := {
  defValue := 0
  descr    := "Yolo proof reconstruction: 0 = replay tactics, 1 = SymM proof-term replay"
}

namespace YoloSymReplay

/-- Steps replayed by proof-term construction. -/
inductive Step where
  | accOtherLeft | keepRight | empLeft | empRight | cancelRight (j : Nat)
deriving Repr

partial def tokens : Syntax → Array String
  | .atom _ v => #[v]
  | .ident _ _ n _ => #[n.eraseMacroScopes.toString]
  | .node _ _ args => args.flatMap tokens
  | .missing => #[]

def classify (stx : Syntax) : Option Step :=
  match (tokens stx).toList with
  | ["apply", "acc_other_left"] => some .accOtherLeft
  | ["apply", "keep_right"] => some .keepRight
  | ["apply", "emp_left"] => some .empLeft
  | ["apply", "emp_right"] => some .empRight
  | ["apply", "process_cancel_right_", n, ";", "my_simp"] => n.toNat?.map .cancelRight
  | _ => none

/-! ## Shared builders -/

def hPropE : Expr := mkConst ``hProp
def consHead : SymM Expr := Sym.shareCommon (mkApp (mkConst ``List.cons [0]) hPropE)
def nilE : SymM Expr := Sym.shareCommon (mkApp (mkConst ``List.nil [0]) hPropE)
def sepHead : SymM Expr := Sym.shareCommon (mkConst ``sep)

def mkCons (x l : Expr) : SymM Expr := do Sym.Internal.mkAppS₂ (← consHead) x l
def mkSep (l : Expr) : SymM Expr := do Sym.Internal.mkAppS (← sepHead) l
def mkLit (xs : Array Expr) (tail : Option Expr := none) : SymM Expr := do
  let mut acc ← match tail with | some t => pure t | none => nilE
  for x in xs.reverse do acc ← mkCons x acc
  return acc
def mkStar (a b : Expr) : SymM Expr := do
  Sym.Internal.mkAppS₂ (← Sym.shareCommon (← getHeads).hstar) a b
def mkImpl (a b : Expr) : SymM Expr := do
  Sym.Internal.mkAppS₂ (← Sym.shareCommon (mkConst ``himpl)) a b

/-- `a ∗ (b ∗ c)` -/
def star3? (e : Expr) : Option (Expr × Expr × Expr) := do
  let_expr HStar.hStar _ _ _ _ a bc := e | none
  let_expr HStar.hStar _ _ _ _ b c := bc | none
  return (a, b, c)

/-- Spine of a literal list (no reduction; lists are kept literal). -/
partial def spine (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  match_expr e with
  | List.nil _ => some acc
  | List.cons _ x xs => spine xs (acc.push x)
  | _ => none

/-- The goal `hla ∗ hlw ∗ hlt ==> hra ∗ hrg ∗ hrt`. -/
structure Ent where
  hla : Expr
  hlw : Expr
  hlt : Expr
  hra : Expr
  hrg : Expr
  hrt : Expr

def Ent.parse? (t : Expr) : Option Ent := do
  let_expr himpl l r := t | none
  let (hla, hlw, hlt) ← star3? l
  let (hra, hrg, hrt) ← star3? r
  return { hla, hlw, hlt, hra, hrg, hrt }

def Ent.lhs (e : Ent) : SymM Expr := do mkStar e.hla (← mkStar e.hlw e.hlt)
def Ent.rhs (e : Ent) : SymM Expr := do mkStar e.hra (← mkStar e.hrg e.hrt)
def Ent.toExpr (e : Ent) : SymM Expr := do mkImpl (← e.lhs) (← e.rhs)

/-- `sep L` with `L` a literal list → its items. -/
def sepItems? (e : Expr) : Option (Array Expr) := do
  let_expr sep l := e | none
  spine l

/-! ## Normalisation: literal, hash-consed lists -/

/-- `sep L` ↦ `sep [literal]` (shared), unfolding `List.append` etc. -/
def normSep (e : Expr) : SymM Expr := do
  let_expr sep l := e | Sym.shareCommon e
  match ← listLit? l with
  | some xs => mkSep (← mkLit (← xs.mapM Sym.shareCommon))
  | none => Sym.shareCommon e

/-- Bring the main goal into normal form (only changes it up to defeq). -/
def normalizeGoal : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e := Ent.parse? t | return
  let t' ← liftSym do
    let e' : Ent := { hla := ← normSep e.hla, hlw := ← normSep e.hlw, hlt := ← normSep e.hlt,
                      hra := ← normSep e.hra, hrg := ← normSep e.hrg, hrt := ← normSep e.hrt }
    e'.toExpr
  unless t' == t do
    replaceMainGoal [← g.replaceTargetDefEq t']

/-! ## Proof-term steps -/

/-- Close the main goal with `pf ?new` where `?new : newTy`; returns `false`
    (doing nothing) if the step does not apply. -/
def runStep (s : Step) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e := Ent.parse? t | return false
  let r? : Option (Ent × (Expr → Expr)) ← liftSym do
    match s with
    | .accOtherLeft =>
      let_expr sep lt := e.hlt | return none
      let_expr List.cons _ x l := lt | return none
      let_expr sep la := e.hla | return none
      let e' := { e with hla := ← mkSep (← mkCons x la), hlt := ← mkSep l }
      let R ← e.rhs
      return some (e', fun ng => mkAppN (mkConst ``acc_other_left) #[x, e.hlw, R, l, la, ng])
    | .keepRight =>
      let_expr sep rt := e.hrt | return none
      let_expr List.cons _ h l' := rt | return none
      let_expr sep ra := e.hra | return none
      let e' := { e with hra := ← mkSep (← mkCons h ra), hrt := ← mkSep l' }
      let L ← e.lhs
      return some (e', fun ng => mkAppN (mkConst ``keep_right) #[h, L, e.hrg, l', ra, ng])
    | .empLeft =>
      let_expr sep lt := e.hlt | return none
      let_expr List.cons _ x l' := lt | return none
      unless x.isConstOf ``hempty do return none
      let e' := { e with hlt := ← mkSep l' }
      let R ← e.rhs
      return some (e', fun ng => mkAppN (mkConst ``emp_left) #[e.hla, e.hlw, R, l', ng])
    | .empRight =>
      let_expr sep rt := e.hrt | return none
      let_expr List.cons _ x l' := rt | return none
      unless x.isConstOf ``hempty do return none
      let e' := { e with hrt := ← mkSep l' }
      let L ← e.lhs
      return some (e', fun ng => mkAppN (mkConst ``emp_right) #[L, e.hra, e.hrg, l', ng])
    | .cancelRight j =>
      let some La := sepItems? e.hla | return none
      let_expr sep rt := e.hrt | return none
      let_expr List.cons _ h l := rt | return none
      unless j < La.size do return none
      -- the item must match (the original replay proves `some h = La[j]?` by `rfl`)
      unless Sym.isSameExpr La[j]! h ||
          (← withAssignableSyntheticOpaque (isDefEq La[j]! h)) do return none
      let A := La[:j].toArray
      let B := La[j+1:].toArray
      let e' := { e with hla := ← mkSep (← mkLit (A ++ B)), hrt := ← mkSep l }
      let litA ← mkLit A
      let litB ← mkLit B
      return some (e', fun ng => mkAppN (mkConst ``cancel_r_split) #[litA, litB, l, h, e.hra, e.hrg, ng])
  let some (e', mkPf) := r? | return false
  let newTy ← liftSym e'.toExpr
  let ng ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
  g.assign (mkPf ng)
  replaceMainGoal [ng.mvarId!]
  return true

/-- Replay one recorded script. -/
def replay (script : Array Syntax) (sym : Bool) : TacticM Unit := do
  if !sym then
    for tac in script do evalTactic tac
    return
  withYoloSym .sym do
    normalizeGoal
    for tac in script do
      if let some s := classify tac then
        if ← runStep s then continue
      evalTactic tac
      normalizeGoal

end YoloSymReplay

elab "apply_script" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  let script ← tacticScriptRef.get
  let some arr := script.get? decl | throwError "no proof for that lemma"
  let some pos := (← currentPositionInTacticScriptRef.get).get? decl
    | throwError "current position error"
  let sym := hsimp.prMode.get (← getOptions) == 1
  YoloSymReplay.replay arr[pos]! sym
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl (pos + 1))
