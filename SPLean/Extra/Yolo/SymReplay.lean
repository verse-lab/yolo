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

register_option hsimp.prTreeMin : Nat := {
  defValue := 0
  descr    := "prLemma = 3: minimal length of the left-hand list for switching to the tree form"
}

register_option hsimp.prLemma : Nat := {
  defValue := 0
  descr    := "SymM replay, cancellation lemma form (ablation): 0 = split `A ++ h :: B`, \
               1 = original index lemmas (side conditions by `Eq.refl`, checked by the kernel), \
               2 = split over `List.append`"
}

register_option hsimp.prShare : Bool := {
  defValue := false
  descr    := "SymM replay (ablation): hash-cons the reconstruction state (false: plain terms)"
}

register_option hsimp.prSepNorm : Bool := {
  defValue := true
  descr    := "SymM replay (ablation): structural `sep_norm` (false: the `simp`-based one)"
}

initialize yoloShareRef : IO.Ref Bool ← IO.mkRef true

register_option hsimp.prMode : Nat := {
  defValue := 1
  descr    := "Yolo proof reconstruction: 0 = replay tactics, 1 = SymM proof-term replay"
}

register_option hsimp.prProfile : Bool := {
  defValue := false
  descr    := "accumulate proof-reconstruction time per step kind (print with `#yolo_prof`)"
}

/-- step kind ↦ (count, total ns) -/
initialize yoloProfRef : IO.Ref (Std.HashMap String (Nat × Nat)) ← IO.mkRef ∅

def yoloProfAdd (k : String) (ns : Nat) : BaseIO Unit :=
  yoloProfRef.modify fun m => let (c, t) := m.getD k (0, 0); m.insert k (c + 1, t + ns)

/-- Time `x` under key `k` if profiling is enabled. -/
def yoloProfiled [Monad m] [MonadLiftT BaseIO m] [MonadOptions m] (k : String) (x : m α) : m α := do
  if hsimp.prProfile.get (← getOptions) then
    let t0 ← IO.monoNanosNow
    let a ← x
    yoloProfAdd k ((← IO.monoNanosNow) - t0)
    return a
  else x

namespace YoloSymReplay

partial def tokens : Syntax → Array String
  | .atom _ v => #[v]
  | .ident _ _ n _ => if n.eraseMacroScopes.isAnonymous then #[] else #[n.eraseMacroScopes.toString]
  | .node _ _ args => args.flatMap tokens
  | .missing => #[]

/-! ## Shared builders -/

def hPropE : Expr := mkConst ``hProp
def shareIf (e : Expr) : SymM Expr := do
  if (← yoloShareRef.get) then Sym.shareCommon e else return e
def consHead : SymM Expr := shareIf (mkApp (mkConst ``List.cons [0]) hPropE)
def nilE : SymM Expr := shareIf (mkApp (mkConst ``List.nil [0]) hPropE)
def sepHead : SymM Expr := shareIf (mkConst ``sep)

def app1 (f a : Expr) : SymM Expr := do
  if (← yoloShareRef.get) then Sym.Internal.mkAppS f a else return mkApp f a
def app2 (f a b : Expr) : SymM Expr := do
  if (← yoloShareRef.get) then Sym.Internal.mkAppS₂ f a b else return mkApp2 f a b

def mkCons (x l : Expr) : SymM Expr := do app2 (← consHead) x l
def mkSep (l : Expr) : SymM Expr := do app1 (← sepHead) l
def mkLit (xs : Array Expr) (tail : Option Expr := none) : SymM Expr := do
  let mut acc ← match tail with | some t => pure t | none => nilE
  for x in xs.reverse do acc ← mkCons x acc
  return acc
def mkStar (a b : Expr) : SymM Expr := do
  app2 (← shareIf (← getHeads).hstar) a b
def mkImpl (a b : Expr) : SymM Expr := do
  app2 (← shareIf (mkConst ``himpl)) a b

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

/-- Strip singleton wrappers `sep [x]` (definitionally `x`). -/
partial def unwrapSep1 (e : Expr) : Expr :=
  match_expr e with
  | sep l => match_expr l with
    | List.cons _ x t => match_expr t with
      | List.nil _ => unwrapSep1 x
      | _ => e
    | _ => e
  | _ => e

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
  let_expr sep l := e | shareIf e
  match ← listLit? l with
  | some xs => mkSep (← mkLit (← xs.mapM shareIf))
  | none => shareIf e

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

/-! ## Balanced-tree accumulator (`hsimp.prLemma = 3`)

During a run of cancellations the left-hand accumulator `sep L` is replaced by
`sepO T` for a balanced tree `T` (`tree_intro`), cancelled atoms are marked `none`
(`cancel_r_tree`, `cancel_hsingle_tree`), and the remaining atoms are converted back
to a literal list before any other step (`tree_elim`). `MT` mirrors `T` at the meta
level, shares the `Expr` of every unchanged subtree, and counts the remaining atoms of
each subtree, so the `j`-th remaining atom is found in logarithmic time. -/

inductive MT where
  | leaf
  | node (l : MT) (x : Option Expr) (r : MT) (cnt : Nat) (e : Expr)
  deriving Inhabited

def MT.cnt : MT → Nat | .leaf => 0 | .node _ _ _ c _ => c
def MT.expr : MT → Expr | .leaf => mkConst ``OTree.leaf | .node _ _ _ _ e => e

def optE : Option Expr → Expr
  | some v => mkApp2 (mkConst ``Option.some [0]) hPropE v
  | none => mkApp (mkConst ``Option.none [0]) hPropE

def MT.mk (l : MT) (x : Option Expr) (r : MT) : MT :=
  .node l x r (l.cnt + (if x.isSome then 1 else 0) + r.cnt)
    (mkApp3 (mkConst ``OTree.node) l.expr (optE x) r.expr)

partial def MT.build (xs : Array Expr) (lo hi : Nat) : MT :=
  if lo ≥ hi then .leaf else
  let m := (lo + hi) / 2
  MT.mk (MT.build xs lo m) (some xs[m]!) (MT.build xs (m + 1) hi)

/-- Path to, and atom at, the `j`-th remaining atom (in order). -/
partial def MT.find : MT → Nat → Option (List Bool × Expr)
  | .leaf, _ => none
  | .node l x r _ _, j =>
    if j < l.cnt then (l.find j).map fun (p, a) => (false :: p, a)
    else match x with
      | some a =>
        if j == l.cnt then some ([], a)
        else (r.find (j - l.cnt - 1)).map fun (p, a) => (true :: p, a)
      | none => (r.find (j - l.cnt)).map fun (p, a) => (true :: p, a)

partial def MT.del : MT → List Bool → MT
  | .leaf, _ => .leaf
  | .node l _ r _ _, [] => MT.mk l none r
  | .node l x r _ _, false :: p => MT.mk (l.del p) x r
  | .node l x r _ _, true :: p => MT.mk l x (r.del p)

partial def MT.items : MT → Array Expr → Array Expr
  | .leaf, acc => acc
  | .node l x r _ _, acc =>
    let acc := l.items acc
    let acc := match x with | some a => acc.push a | none => acc
    r.items acc

def boolPath (p : List Bool) : Expr :=
  p.foldr (fun b acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Bool)
    (mkConst (if b then ``Bool.true else ``Bool.false)) acc) (mkApp (mkConst ``List.nil [0]) (mkConst ``Bool))

def reflE (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty e
def listHPropE : Expr := mkApp (mkConst ``List [0]) hPropE

initialize yoloTreeRef : IO.Ref (Option MT) ← IO.mkRef none

/-- Replace the main goal `g : ty` by `newTy`, proved by `mkPf ng`. -/
def advance (g : MVarId) (newTy : Expr) (mkPf : Expr → Expr) : TacticM MVarId := do
  let ng ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
  g.assign (mkPf ng)
  replaceMainGoal [ng.mvarId!]
  return ng.mvarId!

/-- Convert the tree accumulator back to a literal list (no-op if inactive). -/
def treeElim : TacticM Unit := do
  let some t ← yoloTreeRef.get | return
  yoloTreeRef.set none
  if (← getUnsolvedGoals).isEmpty then return
  withMainContext do
  let g ← getMainGoal
  let some e := Ent.parse? (← instantiateMVars (← g.getType)) | return
  let la ← liftSym (mkLit (t.items #[]))
  let W ← liftSym (mkStar e.hlw e.hlt)
  let R ← liftSym e.rhs
  let newTy ← liftSym (do mkImpl (← mkStar (← mkSep la) W) R)
  discard <| advance g newTy fun ng =>
    mkAppN (mkConst ``tree_elim) #[t.expr, la, W, R, reflE listHPropE la, ng]

/-- One cancellation step on the tree accumulator (switching to it if needed). -/
def runTreeStep (s : YStep) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return false
  withMainContext do
  let g ← getMainGoal
  let some e := Ent.parse? (← instantiateMVars (← g.getType)) | return false
  -- switch to the tree form
  let (g, e, t) ← match ← yoloTreeRef.get with
    | some t => pure (g, e, t)
    | none =>
      let_expr sep laE := e.hla | return false
      let some La := sepItems? e.hla | return false
      if La.size < hsimp.prTreeMin.get (← getOptions) then return false
      let t := MT.build La 0 La.size
      let W ← liftSym (mkStar e.hlw e.hlt)
      let R ← liftSym e.rhs
      let hla' := mkApp (mkConst ``sepO) t.expr
      let newTy ← liftSym (do mkImpl (← mkStar hla' W) R)
      let g' ← advance g newTy fun ng =>
        mkAppN (mkConst ``tree_intro) #[laE, t.expr, W, R, reflE listHPropE laE, ng]
      yoloTreeRef.set (some t)
      pure (g', { e with hla := hla' }, t)
  let_expr sep rt := e.hrt | return false
  let_expr List.cons _ hd l := rt | return false
  match s with
  | .cancelRight j =>
    let some (p, a) := t.find j | return false
    unless Sym.isSameExpr a hd || (← withAssignableSyntheticOpaque (isDefEq a hd)) do return false
    let t' := t.del p
    let e' := { e with hla := mkApp (mkConst ``sepO) t'.expr, hrt := ← liftSym (mkSep l) }
    discard <| advance g (← liftSym e'.toExpr) fun ng =>
      mkAppN (mkConst ``cancel_r_tree) #[t.expr, boolPath p, hd, e.hra, e.hrg, l, reflE hPropE a, ng]
    yoloTreeRef.set (some t')
    return true
  | .cancelHsingle i =>
    let_expr hsingle ptr v2 := unwrapSep1 hd | return false
    let some (q, a) := t.find i | return false
    let_expr hsingle ptr' v1 := unwrapSep1 a | return false
    unless Sym.isSameExpr ptr ptr' || (← withAssignableSyntheticOpaque (isDefEq ptr ptr')) do return false
    let t' := t.del q
    let e' := { e with hla := mkApp (mkConst ``sepO) t'.expr, hrt := ← liftSym (mkSep l) }
    let eqG ← mkFreshExprSyntheticOpaqueMVar (← mkEq v1 v2)
    discard <| advance g (← liftSym e'.toExpr) fun ng =>
      mkAppN (mkConst ``cancel_hsingle_tree)
        #[t.expr, boolPath q, ptr, v1, v2, e.hlw, e.hlt, e.hra, e.hrg, l, reflE hPropE a, ng, eqG]
    yoloTreeRef.set (some t')
    let rest ← getGoals
    setGoals [eqG.mvarId!]
    evalTactic (← `(tactic| xsimp_hsingle_discharge))
    let eqRem ← getUnsolvedGoals
    setGoals (rest.head! :: eqRem ++ rest.tail)
    return true
  | _ => return false

/-- Close the main goal with `pf ?new` where `?new : newTy`; returns `false`
    (doing nothing) if the step does not apply. -/
def runStep (s : YStep) : TacticM Bool := do
  let lemmaForm := hsimp.prLemma.get (← getOptions)
  let splitLemma := if lemmaForm == 2 then ``cancel_r_split_app else ``cancel_r_split
  if (← getUnsolvedGoals).isEmpty then return false
  withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e := Ent.parse? t | return false
  -- the new main goal, plus an optional side goal `v₁ = v₂` (points-to cancellation)
  let side : IO.Ref (Option Expr) ← IO.mkRef none
  let r? : Option (Ent × (Expr → Expr)) ← liftSym do
    match s with
    | .tac _ => return none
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
      if lemmaForm == 1 then
        -- original index lemma; `some h = L[j]?` by `Eq.refl`, `L.eraseIdx j` given literally
        let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) hPropE)
          (mkApp2 (mkConst ``Option.some [0]) hPropE h)
        let La' ← mkLit La
        return some (e', fun ng => mkAppN (mkConst ``process_cancel_right_)
          #[h, e.hra, e.hrg, mkNatLit j, l, La', refl, ng])
      let litA ← mkLit A
      let litB ← mkLit B
      return some (e', fun ng => mkAppN (mkConst splitLemma) #[litA, litB, l, h, e.hra, e.hrg, ng])
    | .cancelHsingle i =>
      let some La := sepItems? e.hla | return none
      let_expr sep rt := e.hrt | return none
      let_expr List.cons _ hd l := rt | return none
      let_expr hsingle p v2 := unwrapSep1 hd | return none
      unless i < La.size do return none
      let_expr hsingle p' v1 := unwrapSep1 La[i]! | return none
      unless Sym.isSameExpr p p' || (← withAssignableSyntheticOpaque (isDefEq p p')) do return none
      let A := La[:i].toArray
      let B := La[i+1:].toArray
      let e' := { e with hla := ← mkSep (← mkLit (A ++ B)), hrt := ← mkSep l }
      let litA ← mkLit A
      let litB ← mkLit B
      let eqTy ← mkEq v1 v2
      let eqG ← mkFreshExprSyntheticOpaqueMVar eqTy
      side.set (some eqG)
      if lemmaForm == 1 then
        let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) hPropE)
          (mkApp2 (mkConst ``Option.some [0]) hPropE La[i]!)
        let La' ← mkLit La
        return some (e', fun ng => mkAppN (mkConst ``cancel_same_hsingle_right)
          #[La', p, e.hlw, e.hlt, e.hra, e.hrg, l, v2, mkNatLit i, v1, refl, ng, eqG])
      return some (e', fun ng => mkAppN (mkConst ``cancel_hsingle_split)
        #[litA, litB, l, p, v1, v2, e.hlw, e.hlt, e.hra, e.hrg, ng, eqG])
  let some (e', mkPf) := r? | return false
  let newTy ← liftSym e'.toExpr
  let ng ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
  g.assign (mkPf ng)
  replaceMainGoal [ng.mvarId!]
  if let some eqG ← side.get then
    -- discharge `v₁ = v₂` as the original replay does; keep it as a goal otherwise
    let rest ← getGoals
    setGoals [eqG.mvarId!]
    evalTactic (← `(tactic| xsimp_hsingle_discharge))
    let eqRem ← getUnsolvedGoals
    setGoals (rest.head! :: eqRem ++ rest.tail)
  return true

/-- The tactic the original implementation recorded for a step. -/
def _root_.YStep.toSyntax : YStep → MetaM Syntax
  | .tac stx => return stx
  | .accOtherLeft => `(tacticSeq| apply acc_other_left)
  | .keepRight => `(tacticSeq| apply keep_right)
  | .empLeft => `(tacticSeq| apply emp_left)
  | .empRight => `(tacticSeq| apply emp_right)
  | .cancelRight j => `(tacticSeq| apply process_cancel_right_ $(numLit j) ; my_simp)
  | .cancelHsingle i =>
    `(tacticSeq| apply cancel_same_hsingle_right $(numLit i) _ (by rfl) <;> xsimp_hsingle_discharge)

/-- Profiling key of a step: its head lemma/tactic. -/
def stepKey : YStep → String
  | .tac stx => match (tokens stx).toList with
    | "apply" :: n :: _ => n
    | n :: _ => n
    | [] => "?"
  | .accOtherLeft => "acc_other_left"
  | .keepRight => "keep_right"
  | .empLeft => "emp_left"
  | .empRight => "emp_right"
  | .cancelRight _ => "process_cancel_right_"
  | .cancelHsingle _ => "cancel_same_hsingle_right"

/-- Replay one recorded certificate. -/
def replay (script : Array YStep) (sym : Bool) : TacticM Unit := do
  if !sym then
    for st in script do yoloProfiled ("tac:" ++ stepKey st) (evalTactic (← st.toSyntax))
    return
  yoloShareRef.set (hsimp.prShare.get (← getOptions))
  withYoloSym .sym do
    yoloProfiled "sym:normalize" normalizeGoal
    let tree := hsimp.prLemma.get (← getOptions) == 3
    yoloTreeRef.set none
    for st in script do
      let isCancel := st matches .cancelRight _ || st matches .cancelHsingle _
      if tree && isCancel then
        if ← yoloProfiled ("tree:" ++ stepKey st) (runTreeStep st) then continue
      if tree then yoloProfiled "tree:elim" treeElim
      if !(st matches .tac _) then
        if ← yoloProfiled ("sym:" ++ stepKey st) (runStep st) then continue
        if hsimp.prProfile.get (← getOptions) then yoloProfAdd ("fallback:" ++ stepKey st) 0
      yoloProfiled ("tac:" ++ stepKey st) (evalTactic (← st.toSyntax))
      yoloProfiled "sym:normalize" normalizeGoal
    if tree then treeElim

end YoloSymReplay

elab "apply_script" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  let script ← yoloTraceRef.get
  let some arr := script.get? decl | throwError "no proof for that lemma"
  let some pos := (← currentPositionInTacticScriptRef.get).get? decl
    | throwError "current position error"
  let sym := hsimp.prMode.get (← getOptions) == 1
  YoloSymReplay.replay arr[pos]! sym
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl (pos + 1))

elab "#yolo_prof" : command => do
  let m ← yoloProfRef.get
  let rows := m.toList.toArray.qsort (fun a b => a.2.2 > b.2.2)
  let lines := rows.toList.map fun (k, c, t) => s!"{k}: {c} × → {t / 1000000} ms"
  Lean.logInfo m!"YOLOPROF\n{String.intercalate "\n" lines}"
  yoloProfRef.set ∅

/-- `yprof "key" => tac`: run `tac`, accounting its time under `key` when profiling. -/
elab "yprof " k:str " => " t:tactic : tactic => yoloProfiled k.getString (evalTactic t)

/-! ## Fast `sep_norm`: normal form + structural equality proof

`sep_norm` rewrites `Q ==> R` into the list form produced by `toSep`, proving the
equation with `simp [hstar_assoc, sep]`, which dominated reconstruction time on
realistic proofs. Here the same normal form (with literal list spines) is
computed together with a proof term, in one structural pass:
`h₁ ∗ h₂ = sep (G₁ ++ G₂)` by congruence and `unpack_sep''`; wands, `∃ʰ`, `∀ʰ`
by congruence (`funext` under binders); `sep [x] ≡ x` and appends of literal
lists hold definitionally. -/

namespace YoloSepNorm

def hPropE : Expr := mkConst ``hProp
def nilE : Expr := mkApp (mkConst ``List.nil [0]) hPropE
def consE (x l : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) hPropE x l
def sepE (l : Expr) : Expr := mkApp (mkConst ``sep) l
def litE (xs : Array Expr) : Expr := xs.foldr consE nilE

/-- `p : a = b` re-typed as `a = b'` (with `b ≡ b'` definitionally). -/
def retype (p a b' : Expr) : MetaM Expr := do mkExpectedTypeHint p (← mkEq a b')

mutual
/-- Items of `e` as a separating conjunction (`toSep.go`), with `e = sep items`. -/
partial def goList (e : Expr) : MetaM (Array Expr × Expr) := do
  match_expr e with
  | HStar.hStar _ _ _ _ h₁ h₂ =>
    let (G₁, p₁) ← goList h₁
    let (G₂, p₂) ← goList h₂
    -- h₁ ∗ h₂ = sep G₁ ∗ sep G₂ = sep (G₁ ++ G₂)
    let star := e.appFn!.appFn!
    let pc ← mkCongr (← mkCongrArg star p₁) p₂
    let pu ← mkAppM ``unpack_sep'' #[litE G₁, litE G₂]
    let G := G₁ ++ G₂
    return (G, ← retype (← mkEqTrans pc pu) e (sepE (litE G)))
  | _ =>
    let (x, px) ← norm e true
    -- e = x ≡ sep [x]
    return (#[x], ← retype px e (sepE (litE #[x])))

/-- `toSep e isFromGo` together with a proof of `e = toSep e isFromGo`. -/
partial def norm (e : Expr) (fromGo : Bool) : MetaM (Expr × Expr) := do
  match_expr e with
  | HStar.hStar _ _ _ _ _ _ =>
    let (G, p) ← goList e
    return (sepE (litE G), p)
  | HWand.hWand _ _ _ _ h₁ h₂ =>
    let (a, pa) ← norm h₁ false
    let (b, pb) ← norm h₂ false
    let w := mkApp2 e.appFn!.appFn! a b
    let p ← mkCongr (← mkCongrArg e.appFn!.appFn! pa) pb
    return (sepE (litE #[w]), ← retype p e (sepE (litE #[w])))
  | hexists _ j => binder e j
  | hforall _ j => binder e j
  | _ =>
    if fromGo then return (e, ← mkEqRefl e)
    else return (sepE (litE #[e]), ← retype (← mkEqRefl e) e (sepE (litE #[e])))

/-- `∃ʰ`/`∀ʰ`: normalise the body under the binder. -/
partial def binder (e j : Expr) : MetaM (Expr × Expr) := do
  let .lam n tp _ bi := j.consumeMData | return (sepE (litE #[e]), ← retype (← mkEqRefl e) e (sepE (litE #[e])))
  withLocalDecl n bi tp fun x => do
    let (b', pb) ← norm (j.consumeMData.bindingBody!.instantiate1 x) false
    let j' ← mkLambdaFVars #[x] b'
    let hfun ← mkFunExt (← mkLambdaFVars #[x] pb)
    let p ← mkCongrArg e.appFn! hfun
    let e' := mkApp e.appFn! j'
    return (sepE (litE #[e']), ← retype p e (sepE (litE #[e'])))
end

end YoloSepNorm

/-- `sep_norm` via a structurally built equality proof (no `simp`). -/
elab "sep_norm_fast" : tactic => withMainContext do
  let g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData
  let_expr himpl Q R := target | throwError m!"{target} not a xsimp goal"
  let (Q', pQ) ← YoloSepNorm.norm Q false
  let (R', pR) ← YoloSepNorm.norm R false
  let newTarget := mkApp2 target.appFn!.appFn! Q' R'
  let heq ← mkCongr (← mkCongrArg target.appFn!.appFn! pQ) pR   -- target = newTarget
  let ng ← mkFreshExprSyntheticOpaqueMVar newTarget (← g.getTag)
  g.assign (← mkEqMPR heq ng)
  replaceMainGoal [ng.mvarId!]

/-- `sep_norm`, or its structural version in `SymM` replay mode. -/
elab "sep_norm_mode" : tactic => do
  let o ← getOptions
  if hsimp.prMode.get o == 1 && hsimp.prSepNorm.get o then evalTactic (← `(tactic| sep_norm_fast))
  else evalTactic (← `(tactic| sep_norm))
