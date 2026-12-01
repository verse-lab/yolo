import Lean.Elab.Tactic
import Qq

import SPLean.Theories.HProp
import SPLean.Theories.XSimp
import SPLean.Common.Util
import SPLean.Extra.Yolo.SymSupport

/-!
# Yolo: core data structures

* operator tags (`TStar`, `TPure`, …) composed à la *Data Types à la Carte*
  through `Sum` and the `Embed` (`:<:`) class;
* the mixed deep/shallow representation `hprop α` of heap predicates;
* the `xsimp` state (`hState_`) and its accessor class `hStateBasic`;
* conversion `Expr ⇄ hprop`, equality checking (`TIsDefEq`) and
  instantiation of bound variables (`TInstantiate`);
* the `Eval` class implementing the simplification behaviour of an operator.
-/

open Lean Lean.Expr Lean.Meta Qq
open Lean Elab Command Term Meta Tactic

set_option linter.unusedVariables false

/-! ## Operator tags -/

structure TStar deriving Inhabited
structure TPure where
  e : Expr
deriving Inhabited
structure TAtomic where
  e : Expr
deriving Inhabited
structure TTop deriving Inhabited
structure TEmp deriving Inhabited
structure TWand deriving Inhabited
structure TExists where
  n : Name
  t : Expr
deriving Inhabited
structure TForall where
  n : Name
  t : Expr
deriving Inhabited

/-- Heap predicates: a tree whose nodes carry an operator tag of type `α`. -/
inductive hprop (α : Type) where
  | hop (op : α) (args : List (hprop α)) : hprop α
deriving Inhabited, BEq, Repr

instance [Inhabited α] : Inhabited (hprop α) :=
  { default := hprop.hop (Inhabited.default) [] }

/-- The `i`-th argument of a node (`default` if absent). -/
@[inline] def hprop.arg! [Inhabited α] : hprop α → Nat → hprop α
  | .hop _ args, i => args[i]!

/-! ## Data Types à la Carte: injections/projections into a sum of operators -/

class Embed (sub sup : Type) where
  inj : sub → sup
  prj : sup → Option sub

instance : Embed f f where
  inj := id
  prj := some

instance : Embed f (Sum f g) where
  inj := Sum.inl
  prj | .inl fx => some fx
      | .inr _  => none

instance [Embed f g] : Embed f (Sum h g) where
  inj x := Sum.inr (Embed.inj x)
  prj | .inl _  => none
      | .inr gx => Embed.prj gx

@[inline] def matchExpr {f g : Type} [Embed g f] (expr : f) : Option g := Embed.prj expr

/-- Build a node of operator `op`. -/
@[inline] def hprop.mk [Embed β α] (op : β) (args : List (hprop α) := []) : hprop α :=
  .hop (Embed.inj op) args

/-- The conjuncts of a separating conjunction (or the singleton list otherwise). -/
def hprop.toList [Embed TStar α] (h : hprop α) : List (hprop α) :=
  match h with
  | .hop op l =>
    match (matchExpr op : Option TStar) with
    | some _ => l
    | none   => [h]

/-! ## The reconstruction certificate

The unverified phase records, for every simplification step, a `YStep`: either
one of the frequent structural steps (interpreted directly by the `SymM`
replay, see `SymReplay.lean`) or a tactic (`tac`), replayed with `evalTactic`.
`YStep.toSyntax` (in `SymReplay.lean`) renders every step as the tactic the
original implementation recorded. -/

inductive YStep where
  | tac (stx : Syntax)
  | accOtherLeft
  | keepRight
  | empLeft
  | empRight
  | cancelRight (j : Nat)
  | cancelHsingle (i : Nat)
deriving Inhabited

/-- Certificates recorded per declaration (one per call of the simplifier). -/
initialize yoloTraceRef : IO.Ref (Std.HashMap Name (Array (Array YStep))) ← IO.mkRef ∅

/-! ## Simplification state -/

/-- The six components of `xsimp`'s state (see Sec. 3.1 of the paper) plus the
    recorded proof-reconstruction script. -/
structure hState_ (α : Type) where
  hla   : List (hprop α)
  hlw   : List (hprop α)
  hlt   : List (hprop α)
  hra   : List (hprop α)
  hrg   : Bool
  hrt   : List (hprop α)
  tacticScript : Array YStep
deriving Inhabited

/-- Accessors of a simplification state. Abstracted so that clients (e.g. LGTM)
    can carry additional state. -/
class hStateBasic (α : Type) (st : Type → Type) where
  get_hla : st α → List (hprop α)
  get_hlw : st α → List (hprop α)
  get_hlt : st α → List (hprop α)
  get_hrt : st α → List (hprop α)
  get_hrg : st α → Bool
  get_hra : st α → List (hprop α)
  get_tacticScript : st α → Array YStep
  set_hla : List (hprop α) → st α → st α
  set_hlw : List (hprop α) → st α → st α
  set_hlt : List (hprop α) → st α → st α
  set_hrt : List (hprop α) → st α → st α
  set_hrg : Bool → st α → st α
  set_hra : List (hprop α) → st α → st α
  set_tacticScript : Array YStep → st α → st α
  init : st α

instance [Inhabited (hState_ α)] : hStateBasic α hState_ where
  get_hla := (·.hla)
  get_hlw := (·.hlw)
  get_hlt := (·.hlt)
  get_hrt := (·.hrt)
  get_hrg := (·.hrg)
  get_hra := (·.hra)
  get_tacticScript := (·.tacticScript)
  set_hla v st := { st with hla := v }
  set_hlw v st := { st with hlw := v }
  set_hlt v st := { st with hlt := v }
  set_hrt v st := { st with hrt := v }
  set_hrg v st := { st with hrg := v }
  set_hra v st := { st with hra := v }
  set_tacticScript v st := { st with tacticScript := v }
  init := default

section accessors
variable [hStateBasic α hstate']
open hStateBasic

abbrev YoloM (α : Type) (hstate' : Type → Type) := StateRefT (hstate' α) TacticM

@[inline] def getHla : YoloM α hstate' (List (hprop α)) := return get_hla (← get)
@[inline] def getHlw : YoloM α hstate' (List (hprop α)) := return get_hlw (← get)
@[inline] def getHlt : YoloM α hstate' (List (hprop α)) := return get_hlt (← get)
@[inline] def getHra : YoloM α hstate' (List (hprop α)) := return get_hra (← get)
@[inline] def getHrg : YoloM α hstate' Bool := return get_hrg (← get)
@[inline] def getHrt : YoloM α hstate' (List (hprop α)) := return get_hrt (← get)

def hla.set (v : List (hprop α)) : YoloM α hstate' Unit := modify (set_hla v)
def hlw.set (v : List (hprop α)) : YoloM α hstate' Unit := modify (set_hlw v)
def hlt.set (v : List (hprop α)) : YoloM α hstate' Unit := modify (set_hlt v)
def hra.set (v : List (hprop α)) : YoloM α hstate' Unit := modify (set_hra v)
def hrg.set (v : Bool) : YoloM α hstate' Unit := modify (set_hrg v)
def hrt.set (v : List (hprop α)) : YoloM α hstate' Unit := modify (set_hrt v)

/-- Record a step of the reconstruction certificate. -/
def pushStep (s : YStep) : YoloM α hstate' Unit :=
  modify fun st => set_tacticScript ((get_tacticScript st).push s) st

/-- Record a step given as a tactic. -/
def tacticScript.push (script : Syntax) : YoloM α hstate' Unit := pushStep (.tac script)

/-- Drop the head of `Hlt` (the item being processed on the left). -/
def popHlt : YoloM α hstate' Unit := do hlt.set (← getHlt).tail
/-- Drop the head of `Hrt` (the item being processed on the right). -/
def popHrt : YoloM α hstate' Unit := do hrt.set (← getHrt).tail

end accessors

@[inline] def numLit (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

/-! ## `hprop → Expr` -/

class ToExprT (α : Type) where
  toExpr (op : α) (args : List Expr) : MetaM Expr

instance {α β : Type} [ToExprT α] [ToExprT β] : ToExprT (Sum α β) where
  toExpr | .inl a, y => ToExprT.toExpr a y
         | .inr b, y => ToExprT.toExpr b y

instance : ToExprT TEmp where toExpr _ _ := return mkConst ``hempty
instance : ToExprT TTop where toExpr _ _ := return mkConst ``htop
instance : ToExprT TPure where toExpr x _ := mkHPure x.e
instance : ToExprT TAtomic where toExpr x _ := return x.e
instance : ToExprT TWand where
  toExpr _ y := mkHWand y[0]! y[1]!
instance : ToExprT TStar where
  toExpr _ y := do
    match y with
    | [] => return mkConst ``hempty
    | h :: hs => hs.foldlM (init := h) fun acc h' => mkHStar acc h'
instance : ToExprT TExists where
  toExpr x y := do yoloShare (← mkAppM ``hexists #[Lean.mkLambda x.n BinderInfo.default x.t y[0]!])
instance : ToExprT TForall where
  toExpr x y := do yoloShare (← mkAppM ``hforall #[Lean.mkLambda x.n BinderInfo.default x.t y[0]!])

mutual
partial def ListToExpr [ToExprT α] : List (hprop α) → MetaM (List Expr)
  | [] => return []
  | h :: hs => return (← hprop.toExpr h) :: (← ListToExpr hs)

partial def hprop.toExpr [ToExprT α] : hprop α → MetaM Expr
  | .hop op args => do ToExprT.toExpr op (← ListToExpr args)
end

/-! ## `Expr → hprop` -/

/-- Extension point: extra recognisers for user-defined operators. -/
class HasToHprop (β : Type) (α : Type) where
  toHprop : List (Expr → (Expr → hprop α) → (Expr → List (hprop α)) → Option (hprop α))
  toHpropGo : List (Expr → (Expr → hprop α) → (Expr → List (hprop α)) → Option (List (hprop α)))

def topToHprop {γ : Type} [Embed TTop γ] (e : Expr)
    (_ : Expr → hprop γ) (_ : Expr → List (hprop γ)) : Option (hprop γ) :=
  match_expr e with
  | htop => some (hprop.mk TTop.mk)
  | _    => none

def hwandToHprop {γ : Type} [Embed TWand γ] (e : Expr)
    (f : Expr → hprop γ) (_ : Expr → List (hprop γ)) : Option (hprop γ) :=
  match_expr e with
  | HWand.hWand _ _ _ _ h₁ h₂ => some (hprop.mk TWand.mk [f h₁, f h₂])
  | _    => none

instance [Embed TTop γ] : HasToHprop TTop γ where toHprop := [topToHprop]; toHpropGo := []
instance [Embed TWand γ] : HasToHprop TWand γ where toHprop := [hwandToHprop]; toHpropGo := []
instance : HasToHprop TStar γ    where toHprop := []; toHpropGo := []
instance : HasToHprop TPure γ    where toHprop := []; toHpropGo := []
instance : HasToHprop TEmp γ     where toHprop := []; toHpropGo := []
instance : HasToHprop TAtomic γ  where toHprop := []; toHpropGo := []
instance : HasToHprop TExists γ  where toHprop := []; toHpropGo := []
instance : HasToHprop TForall γ  where toHprop := []; toHpropGo := []

instance {α β : Type} [HasToHprop α γ] [HasToHprop β γ] : HasToHprop (Sum α β) γ where
  toHprop := HasToHprop.toHprop (β := α) (α := γ) ++ HasToHprop.toHprop (β := β) (α := γ)
  toHpropGo := []

def runToHprop {α γ : Type} [HasToHprop α γ] (f : Expr → hprop γ) (go : Expr → List (hprop γ))
    (e : Expr) : Option (hprop γ) :=
  (HasToHprop.toHprop (β := α) (α := γ)).foldl (init := none) fun
    | some h, _ => some h
    | none, toHpropFn => toHpropFn e f go

partial def Lean.Expr.toHprop [Inhabited α] [Embed TStar α] [Embed TWand α] [Embed TEmp α] [Embed TPure α] [Embed TAtomic α] [Embed TTop α] [Embed TExists α] [Embed TForall α] [HasToHprop α α] (e : Expr) : hprop α :=
  match_expr e with
  | HStar.hStar _ _ _ _ h₁ h₂ => hprop.mk TStar.mk (go h₁ ++ go h₂)
  | hpure p => hprop.mk (TPure.mk p)
  | hempty => hprop.mk TEmp.mk
  | hexists _ j =>
    match j.consumeMData with
    | lam n tp bd _ => hprop.mk (TExists.mk n tp) [bd.toHprop]
    | _ => panic! s!"{j} is not a valid existential quantifier"
  | hforall _ j =>
    match j.consumeMData with
    | lam n tp bd _ => hprop.mk (TForall.mk n tp) [bd.toHprop]
    | _ => panic! s!"{j} is not a valid universal quantifier"
  | _ =>
    match runToHprop toHprop (α := α) go e with
    | some a => a
    | none => hprop.mk (TAtomic.mk e)
where
  go (e : Expr) : List (hprop α) :=
    match_expr e with
    | HStar.hStar _ _ _ _ h₁ h₂ => go h₁ ++ go h₂
    | _ => [e.toHprop]

/-- Read the main goal `Q ==> R` into a fresh state. -/
def getEntailment [hStateBasic α hstate'] [Inhabited α] [Embed TStar α] [Embed TWand α] [Embed TEmp α] [Embed TPure α] [Embed TAtomic α] [Embed TTop α] [Embed TExists α] [Embed TForall α] [HasToHprop α α] : TacticM (hstate' α) :=
  withMainContext do
    let target ← yoloShare (← getMainTarget).consumeMData
    let some (Q, R) := target.app2? ``himpl | throwError m!"{target} not a xsimp goal"
    let st := hStateBasic.set_hlt (α := α) (st := hstate') Q.toHprop.toList hStateBasic.init
    return hStateBasic.set_hrt (α := α) (st := hstate') R.toHprop.toList st

/-! ## Equality of heap predicates -/

def Meta.isDefEqAssign (e e' : Expr) : TacticM Bool := withMainContext do
  withAssignableSyntheticOpaque <| Meta.isDefEq e e'

/-- Equality of the expressions carried by atoms/pure facts: a quick check
    (see `SymSupport.lean`), falling back to `isDefEq`. -/
def atomIsDefEq (e e' : Expr) : TacticM Bool := do
  match ← quickAtomEq e e' with
  | some b => return b
  | none => Meta.isDefEqAssign e e'

/-- `isDefEq op op' argsEq`: are two nodes with operators `op`, `op'` equal,
    given that their arguments are pairwise equal iff `argsEq`. -/
class TIsDefEq (α : Type) (β : Type) where
  isDefEq (op : α) (op' : β) (isArgsEq : Bool) : TacticM Bool

instance {α β γ : Type} [TIsDefEq α γ] [TIsDefEq β γ] : TIsDefEq (Sum α β) γ where
  isDefEq | .inl a, y, b => TIsDefEq.isDefEq a y b
          | .inr a, y, b => TIsDefEq.isDefEq a y b

instance [Embed TEmp γ] : TIsDefEq TEmp γ where
  isDefEq _ y _ := return (matchExpr y : Option TEmp).isSome
instance [Embed TTop γ] : TIsDefEq TTop γ where
  isDefEq _ y _ := return (matchExpr y : Option TTop).isSome
instance [Embed TPure γ] : TIsDefEq TPure γ where
  isDefEq x y _ := match matchExpr y with
    | some (TPure.mk e') => atomIsDefEq x.e e'
    | none => return false
instance [Embed TAtomic γ] : TIsDefEq TAtomic γ where
  isDefEq x y _ := match matchExpr y with
    | some (TAtomic.mk e') => atomIsDefEq x.e e'
    | none => return false
instance [Embed TWand γ] : TIsDefEq TWand γ where
  isDefEq _ y argsEq := return argsEq && (matchExpr y : Option TWand).isSome
instance [Embed TStar γ] : TIsDefEq TStar γ where
  isDefEq _ y argsEq := return argsEq && (matchExpr y : Option TStar).isSome
instance [Embed TExists γ] : TIsDefEq TExists γ where
  isDefEq x y argsEq := match matchExpr y with
    | some (TExists.mk _ t) => if argsEq then Meta.isDefEqAssign x.t t else return false
    | none => return false
instance [Embed TForall γ] : TIsDefEq TForall γ where
  isDefEq x y argsEq := match matchExpr y with
    | some (TForall.mk _ t) => if argsEq then Meta.isDefEqAssign x.t t else return false
    | none => return false

partial def isArgsEq [TIsDefEq α α] (l l' : List (hprop α)) : TacticM Bool := do
  match l, l' with
  | [], [] => return true
  | .hop op args :: hs, .hop op' args' :: hs' =>
    let argsEq ← isArgsEq args args'
    let eq₁ ← TIsDefEq.isDefEq op op' argsEq
    let eq₂ ← isArgsEq hs hs'
    return eq₁ && eq₂
  | _, _ => return false

def hprop.isDefEq [TIsDefEq α α] : hprop α → hprop α → TacticM Bool
  | .hop op args, .hop op' args' =>
    if args.length != args'.length then return false
    else do TIsDefEq.isDefEq op op' (← isArgsEq args args')

/-- Remove the first element of `l` equal to `h'`; return the rest and its index. -/
def findIdx [TIsDefEq α α] (l : List (hprop α)) (h' : hprop α) :
    TacticM (Option (List (hprop α) × Nat)) := do
  let mut pre : Array (hprop α) := #[]
  let mut rest := l
  let mut i := 0
  repeat
    match rest with
    | [] => return none
    | h :: hs =>
      if ← h.isDefEq h' then return some (pre.toList ++ hs, i)
      pre := pre.push h; rest := hs; i := i + 1
  return none

/-- Find a points-to `p' ~~> v'` with `p' ≡ p` in `l`; return the remaining list,
    the value `v'` and the index. -/
def findPointerIdx [Embed TAtomic α] (l : List (hprop α)) (p : Expr) :
    TacticM ((List (hprop α) × Expr) × Nat) := do
  let mut pre : Array (hprop α) := #[]
  let mut rest := l
  let mut i := 0
  repeat
    match rest with
    | [] => throwError "not equal"
    | h :: hs =>
      let .hop op _ := h
      if let some (TAtomic.mk e) := (matchExpr op : Option TAtomic) then
        let r? : Option Expr ← match_expr e with
          | hsingle p' v' =>
            if p'.isMVar then pure none
            else if ← (try withAssignableSyntheticOpaque <| isDefEq p' p catch _ => pure false)
            then pure (some v') else pure none
          | _ => pure none
        if let some v' := r? then return ((pre.toList ++ hs, v'), i)
      pre := pre.push h; rest := hs; i := i + 1
  throwError "not equal"

/-! ## Goal manipulation helpers -/

/-- Add `expr` as a new goal right after the main goal. -/
def myAddGoal (expr : Expr) : TacticM Unit := withMainContext do
  let newGoal ← mkFreshExprMVar expr
  match ← getGoals with
  | [] => throwError "no goals"
  | mainGoal :: goals => setGoals (mainGoal :: newGoal.mvarId! :: goals)

/-- Add `expr` as a new first goal. -/
def myAddGoalLeft (expr : Expr) : TacticM Unit := withMainContext do
  let newGoal ← mkFreshExprMVar expr
  setGoals (newGoal.mvarId! :: (← getGoals))

/-- Assume `t` (unverified: justified by `sorry`, to be reconstructed later) and
    remember to revert it. -/
def customHave (t : Expr) : TacticM Unit := withMainContext do
  let name ← Lean.Meta.getUnusedUserName `h
  revExt.modifySSR (Lean.mkIdent name :: ·)
  let val ← mkSorry t (synthetic := true)
  liftMetaTactic fun mvarId => do
    let (_, mvarIdNew) ← (← mvarId.assert name t val).intro1P
    return [mvarIdNew]

/-- Introduce a variable `name : e` (unverified) and return it. -/
def helper (e : Expr) (name : Name) (isForall := false) : TacticM Expr := withMainContext do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let p ← mkSorry e (synthetic := true)
    let (p', mvarIdNew) ← MVarId.intro1P $ ← mvarId.assert name e p
    replaceMainGoal [mvarIdNew]
    if ¬isForall then revExt.modifySSR (Lean.mkIdent name :: ·)
    return mkFVar p'

/-! ## Instantiating bound variables -/

structure InstantiateState where
  old_fvars : Array Expr
  fvars     : Array Expr
  i         : Nat

/-- `change_state` is called before descending into a node's arguments (binders
    extend the substitution); `instantiate` rebuilds the node. -/
class TInstantiate (α : Type) (β : Type) where
  change_state (op : α) (inst_args : List (hprop β)) : StateRefT InstantiateState MetaM Unit
  instantiate (op : α) (inst_args : List (hprop β)) (subst : Expr) :
    StateRefT InstantiateState MetaM (hprop β)

instance {α β : Type} [TInstantiate α γ] [TInstantiate β γ] : TInstantiate (Sum α β) γ where
  instantiate | .inl a, y, s => TInstantiate.instantiate a y s
              | .inr b, y, s => TInstantiate.instantiate b y s
  change_state | .inl a, y => TInstantiate.change_state a y
               | .inr b, y => TInstantiate.change_state b y

/-- Entering a binder: shift the substitution by one bound variable. -/
def enterBinder : StateRefT InstantiateState MetaM Unit :=
  modify fun st => { st with old_fvars := st.fvars, fvars := st.fvars.push (.bvar st.i), i := st.i + 1 }

def instSubst (e subst : Expr) (old := false) : StateRefT InstantiateState MetaM Expr := do
  let st ← get
  return e.instantiate ((if old then st.old_fvars else st.fvars).push subst)

instance [Embed TEmp γ] : TInstantiate TEmp γ where
  change_state _ _ := pure PUnit.unit
  instantiate _ _ _ := return hprop.mk TEmp.mk
instance [Embed TTop γ] : TInstantiate TTop γ where
  change_state _ _ := pure PUnit.unit
  instantiate _ _ _ := return hprop.mk TTop.mk
instance [Embed TPure γ] : TInstantiate TPure γ where
  change_state _ _ := pure PUnit.unit
  instantiate x _ s := return hprop.mk (TPure.mk (← yoloShare (← instSubst x.e s)))
instance [Embed TAtomic γ] : TInstantiate TAtomic γ where
  change_state _ _ := pure PUnit.unit
  instantiate x _ s := return hprop.mk (TAtomic.mk (← yoloShare (← instSubst x.e s)))
instance [Embed TWand γ] : TInstantiate TWand γ where
  change_state _ _ := pure PUnit.unit
  instantiate _ y _ := return hprop.mk TWand.mk y
instance [Embed TStar γ] : TInstantiate TStar γ where
  change_state _ _ := pure PUnit.unit
  instantiate _ y _ := return hprop.mk TStar.mk y
instance [Embed TExists γ] : TInstantiate TExists γ where
  change_state _ _ := enterBinder
  instantiate x y s := return hprop.mk (TExists.mk x.n (← instSubst x.t s (old := true))) y
instance [Embed TForall γ] : TInstantiate TForall γ where
  change_state _ _ := enterBinder
  instantiate x y s := return hprop.mk (TForall.mk x.n (← instSubst x.t s (old := true))) y

mutual
partial def InstantiateList [TInstantiate γ γ] (subst : Expr) :
    List (hprop γ) → StateRefT InstantiateState MetaM (List (hprop γ))
  | [] => return []
  | h :: hs => return (← instantiate' h subst) :: (← InstantiateList subst hs)

partial def instantiate' [TInstantiate γ γ] (h : hprop γ) (subst : Expr) :
    StateRefT InstantiateState MetaM (hprop γ) :=
  match h with
  | .hop op args => do
    -- binders (`change_state`) only scope over this node's arguments: restore the
    -- substitution afterwards, or later siblings are instantiated with a shifted
    -- substitution (leaving loose bound variables, e.g. in `(∃ʰ x, P x) -∗ Q y`)
    let saved ← get
    TInstantiate.change_state op args
    let args' ← InstantiateList subst args
    let r ← TInstantiate.instantiate op args' subst
    set saved
    return r
end

/-- Substitute `subst` for the loose bound variable 0 of `h`. -/
def hprop.instantiate [TInstantiate γ γ] (h : hprop γ) (subst : Expr) : MetaM (hprop γ) :=
  (instantiate' h subst).run' { old_fvars := #[], fvars := #[], i := 0 }

/-! ## Simplification behaviour of operators -/

/-- How an operator is simplified: on the left (`evaluate`), as premise of a
    wand on the left (`evaluateWand`), on the right (`evaluateR`), and when it is
    the only item left on the right (`evaluateLR`, returns `true` when done). -/
class Eval (α : Type) (β : Type) {hstate' : Type → Type} [TIsDefEq β β] [TInstantiate β β]
    [Inhabited β] [hStateBasic β hstate'] where
  evaluate (op : α) (h : hprop β) : StateRefT (hstate' β) TacticM Unit
  evaluateWand (op : α) (h₁ : hprop β) (h₂ : hprop β) : StateRefT (hstate' β) TacticM Unit
  evaluateR (op : α) (h : hprop β) : StateRefT (hstate' β) TacticM Unit
  evaluateLR (op : α) (h : hprop β) : StateRefT (hstate' β) TacticM Bool

instance {α β : Type} [hStateBasic γ hstate'] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]
    [Eval α γ (hstate' := hstate')] [Eval β γ (hstate' := hstate')] :
    Eval (Sum α β) γ (hstate' := hstate') where
  evaluate     | .inl a, y => Eval.evaluate a y     | .inr b, y => Eval.evaluate b y
  evaluateWand | .inl a, y, z => Eval.evaluateWand a y z | .inr b, y, z => Eval.evaluateWand b y z
  evaluateR    | .inl a, y => Eval.evaluateR a y    | .inr b, y => Eval.evaluateR b y
  evaluateLR   | .inl a, y => Eval.evaluateLR a y   | .inr b, y => Eval.evaluateLR b y
