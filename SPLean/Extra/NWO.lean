import Lean.Elab.Tactic
import Qq

import SPLean.Theories.HProp
import SPLean.Theories.XSimp
import SPLean.Common.Util


-- open hprop_scope
open Lean Lean.Expr Lean.Meta Qq
open Lean Elab Command Term Meta Tactic
open Lean.Quote

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

structure TStar
structure TPure where
  e : Expr
structure TAtomic where
  e : Expr
structure TTop
structure TEmp
structure TWand
structure TExists where
  n : Name
  t : Expr
structure TForall where
  n : Name
  t : Expr



instance : Inhabited TStar := ⟨TStar.mk⟩
instance : Inhabited TPure := ⟨TPure.mk Inhabited.default⟩
instance : Inhabited TAtomic := ⟨TAtomic.mk Inhabited.default⟩
instance : Inhabited TEmp := ⟨TEmp.mk⟩
instance : Inhabited TTop := ⟨TTop.mk⟩
instance : Inhabited TWand := ⟨TWand.mk⟩
instance : Inhabited TExists := ⟨TExists.mk Inhabited.default Inhabited.default ⟩
instance : Inhabited TForall := ⟨TForall.mk Inhabited.default Inhabited.default ⟩





inductive hprop (α : Type) where
  | hop (op : α) (args : List (hprop α)) : hprop α
deriving Inhabited, BEq, Repr

instance [Inhabited α] : Inhabited (hprop α) :=
  { default := hprop.hop (Inhabited.default) [] }

structure hState_ (α : Type) where
  hla   : List (hprop α)
  hlw   : List (hprop α)
  hlt   : List (hprop α)
  ----
  hra   : List (hprop α)
  hrg   : Bool
  hrt   : List (hprop α)

  tacticScript : Array Syntax
deriving Inhabited


class hStateBasic (α : Type) (st : Type → Type) where

   /- getters -/
  get_hla : (st α) → List (hprop α)
  get_hlw : (st α) → List (hprop α)
  get_hlt : (st α) → List (hprop α)

  get_hrt : (st α) → List (hprop α)
  get_hrg : (st α) → Bool
  get_hra : (st α) → List (hprop α)

  get_tacticScript : (st α) → Array Syntax


  /- setters-/
  set_hla : List (hprop α) → st α → st α
  set_hlw : List (hprop α) → st α → st α
  set_hlt : List (hprop α) → st α → st α

  set_hrt : List (hprop α) → st α → st α
  set_hrg : Bool → st α → st α
  set_hra : List (hprop α) → st α → st α

  set_tacticScript : Array Syntax → st α → st α

  /- modifiers -/
  modify_hla : (List (hprop α) → List (hprop α)) → StateRefT (st α) TacticM Unit
  modify_hlw : (List (hprop α) → List (hprop α)) → StateRefT (st α) TacticM Unit
  modify_hlt : (List (hprop α) → List (hprop α)) → StateRefT (st α) TacticM Unit
  modify_hrt : (List (hprop α) → List (hprop α)) → StateRefT (st α) TacticM Unit
  modify_hrg : (Bool → Bool) → StateRefT (st α) TacticM Unit
  modify_hra : (List (hprop α) → List (hprop α)) → StateRefT (st α) TacticM Unit
  modify_tacticScript : (Array Syntax → Array Syntax) → StateRefT (st α) TacticM Unit

  init : st α


instance  [Inhabited (hState_ α)]: hStateBasic α hState_ where
  /- getters -/
  get_hla st := st.hla
  get_hlw st := st.hlw
  get_hlt st := st.hlt
  get_hrt st := st.hrt
  get_hrg st := st.hrg
  get_hra st := st.hra
  get_tacticScript st := st.tacticScript

  /- setters -/
  set_hla newHLA st := { st with hla := newHLA }
  set_hlw newHLW st := { st with hlw := newHLW }
  set_hlt newHLT st := { st with hlt := newHLT }
  set_hrt newHRT st := { st with hrt := newHRT }
  set_hrg newHRG st := { st with hrg := newHRG }
  set_hra newHRA st := { st with hra := newHRA }
  set_tacticScript newTS st := { st with tacticScript := newTS }

  /- modifiers -/
  modify_hla f := modify fun st => { st with hla := f st.hla }
  modify_hlw f := modify fun st => { st with hlw := f st.hlw }
  modify_hlt f := modify fun st => { st with hlt := f st.hlt }
  modify_hrt f := modify fun st => { st with hrt := f st.hrt }
  modify_hrg f := modify fun st => { st with hrg := f st.hrg }
  modify_hra f := modify fun st => { st with hra := f st.hra }
  modify_tacticScript f := modify fun st => { st with tacticScript := f st.tacticScript }

  init := default

def hlt.set [hStateBasic α hstate'](newHLT : List (hprop α)) : StateRefT (hstate' α) TacticM Unit :=
  hStateBasic.modify_hlt fun _ => newHLT

def hlw.set [hStateBasic α hstate'] (newHLW : List (hprop α)) : StateRefT (hstate' α) TacticM Unit :=
  hStateBasic.modify_hlw fun _ => newHLW

def hla.set [hStateBasic α hstate'] (newHLA : List (hprop α)) : StateRefT (hstate' α) TacticM Unit :=
  hStateBasic.modify_hla fun _ => newHLA

def hra.set [hStateBasic α hstate'] (newHRA : List (hprop α)) : StateRefT (hstate' α) TacticM Unit :=
  hStateBasic.modify_hra fun _ => newHRA

def hrg.set [hStateBasic α hstate'] (newHRG : Bool) : StateRefT (hstate' α) TacticM Unit :=
  hStateBasic.modify_hrg fun _ => newHRG

def hrt.set [hStateBasic α hstate'] (newHRT : List (hprop α)) : StateRefT (hstate' α) TacticM Unit :=
  hStateBasic.modify_hrt fun _ => newHRT

def tacticScript.push [hStateBasic α hstate'] (script : Syntax) : StateRefT (hstate' α) TacticM Unit :=
  hStateBasic.modify_tacticScript fun ts => ts.push script

class ToExprT (α : Type) where
  toExpr (op : α) (args : List Expr) : MetaM Expr

partial def ToExprTSum {α β : Type} [ToExprT α] [ToExprT β] (x : Sum α β) (y : List Expr) : MetaM Expr:=
  match x with
  | Sum.inl a => ToExprT.toExpr a y
  | Sum.inr b => ToExprT.toExpr b y

instance {α β : Type} [ToExprT α] [ToExprT β] : ToExprT (Sum α β) where
  toExpr x y := ToExprTSum x y


instance : ToExprT TEmp where
  toExpr x y := return mkConst ``hempty
instance : ToExprT TTop where
  toExpr x y := return mkConst ``htop
instance : ToExprT TPure where
  toExpr x y := mkAppM ``hpure #[x.e]

instance : ToExprT TAtomic where
  toExpr x y := return x.e

instance : ToExprT TWand where
  toExpr x y := do
    let (h₁, h₂) := (y[0]!, y[1]!)
    mkAppM ``HWand.hWand #[h₁, h₂]
instance : ToExprT TStar where
  toExpr x y := do
    match y with
    | [] => return mkConst ``hempty
    | [h] => return h
    | h :: hs =>
      let base := h
      hs.foldlM (init := base) fun acc h' => do
        mkAppM ``HStar.hStar #[acc, h']
instance : ToExprT TExists where
  toExpr x y := do
    let body := y[0]!
    mkAppM ``hexists #[Lean.mkLambda x.n BinderInfo.default x.t body]
instance : ToExprT TForall where
  toExpr x y := do
    let body := y[0]!
    mkAppM ``hforall #[Lean.mkLambda x.n BinderInfo.default x.t body]

class Embed (sub sup : Type) where
  inj :  sub → sup
  prj :  sup → Option sub

-- Base case: f :<: f
instance  : Embed f f where
  inj := id
  prj := some

-- Left injection: f :<: (f :+: g)
instance  : Embed f (Sum f g) where
  inj := Sum.inl
  prj s := match s with
    | Sum.inl fx => some fx
    | Sum.inr _ => none

-- Right injection (recursive): f :<: (h :+: g) if f :<: g
instance [Embed f g] : Embed f (Sum h g) where
  inj x := Sum.inr (Embed.inj x)
  prj s := match s with
    | Sum.inl _ => none
    | Sum.inr gx => Embed.prj gx


def matchExpr {f g : Type}  [Embed g f] (expr : f) : Option g :=
  match expr with
  | t => Embed.prj t


def hprop.toList [Embed (TStar) α] (h : (hprop α)) : List (hprop α) :=
  match h with
  | .hop op l =>
    match matchExpr op with
    | some TStar.mk => l
    | _             => [h]

class HasToHprop (β : Type) (α : Type) where
  toHprop : List (Expr → (Expr → hprop α) → (Expr → List (hprop α)) → Option (hprop α))
  toHpropGo : List (Expr → (Expr → hprop α) → (Expr → List (hprop α)) → Option (List (hprop α)))


partial def topToHprop {γ : Type} [Embed TTop γ] (e : Expr)
          (f : Expr → hprop γ) (go : Expr → List (hprop γ))
          : Option (hprop γ)
      := match_expr e with
        | htop => some (hprop.hop (Embed.inj TTop.mk) [])
        | _    => none


partial def hwandToHprop {γ : Type} [Embed TWand γ] (e : Expr)
          (f : Expr → hprop γ) (go : Expr → List (hprop γ))
          : Option (hprop γ)
      := match_expr e with
        | HWand.hWand _ _ _ _ h₁ h₂ =>
          some (hprop.hop (Embed.inj TWand.mk) [f h₁, f h₂])
        | _    => none

instance [Embed TTop γ] : HasToHprop TTop γ   where
  toHprop := [topToHprop]
  toHpropGo := []

instance [Embed TWand γ] : HasToHprop TWand γ where
  toHprop := [hwandToHprop]
  toHpropGo := []

instance [Embed TStar γ] : HasToHprop TStar γ where
  toHprop := []
  toHpropGo := []

instance [Embed TPure γ] : HasToHprop TPure γ where
  toHprop := []
  toHpropGo := []

instance [Embed TEmp γ]     : HasToHprop TEmp γ     where toHprop := []; toHpropGo := []
instance [Embed TAtomic γ]  : HasToHprop TAtomic γ  where toHprop := []; toHpropGo := []
instance [Embed TExists γ]  : HasToHprop TExists γ  where toHprop := []; toHpropGo := []
instance [Embed TForall γ]  : HasToHprop TForall γ  where toHprop := []; toHpropGo := []

instance {α β : Type} [HasToHprop α γ] [HasToHprop β γ] : HasToHprop (Sum α β) γ where
    toHprop := (HasToHprop.toHprop (β:=α) (α := γ)) ++ (HasToHprop.toHprop (β := β) (α := γ))
    toHpropGo := []



def runToHprop {α γ: Type} [HasToHprop α γ] (f : Expr → hprop γ) (go : Expr → List (hprop γ)) (e : Expr)
    : Option (hprop γ) :=
    (HasToHprop.toHprop (β := α) (α := γ)).foldl
      (init := none)
      fun acc toHpropFn =>
        match acc with
        | some h => some h
        | none   => toHpropFn e f go

partial def Lean.Expr.toHprop [Inhabited α] [Embed (TStar) α] [Embed (TWand) α] [Embed TEmp α] [Embed TPure α] [Embed TAtomic α] [Embed TTop α] [Embed TExists α] [Embed TForall α] [HasToHprop α α] (e : Expr) : (hprop α) :=
  match_expr e with
  | HStar.hStar _ _ _ _ h₁ h₂ => hprop.hop (Embed.inj TStar.mk) <| go h₁ ++ go h₂
  | hpure p => hprop.hop (Embed.inj (TPure.mk p)) []
  | hempty => hprop.hop (Embed.inj TEmp.mk) []
  | hexists _ j =>
    match j.consumeMData with
    | lam n tp bd _ => hprop.hop (Embed.inj (TExists.mk n tp)) [bd.toHprop]
    | _ => panic! s!"{j} is not a valid existential quantifier"
  | hforall _ j =>
    match j.consumeMData with
    | lam n tp bd _ =>
      hprop.hop (Embed.inj (TForall.mk n tp)) [bd.toHprop]
    | _ => panic! s!"{j} is not a valid universal quantifier"
  --| htop => hprop.hop (Embed.inj TTop.mk) []
  | _ =>
     match runToHprop toHprop (α := α) go e with
     | some a => a
     | none => hprop.hop (Embed.inj (TAtomic.mk e)) []
  where
go (e : Expr) : List (hprop α) :=
  match_expr e with
  | HStar.hStar _ _ _ _ h₁ h₂ => go h₁ ++ go h₂
  | _ => [e.toHprop]



partial def ListToExpr [ToExprT α] : List (hprop α) → MetaM (List Expr)
| [] => return []
| h::hs => match h with
  | .hop op args => do
    let args' ← ListToExpr args
    return (←(ToExprT.toExpr op args')) :: (←ListToExpr hs)

partial def hprop.toExpr [ToExprT α]: (hprop α) → MetaM Expr
  | hprop.hop op args => do
    ToExprT.toExpr op (←ListToExpr args)

def getEntailment [hStateBasic α hstate'] [Inhabited α] [Embed (TStar) α] [Embed (TWand) α] [Embed TEmp α] [Embed TPure α] [Embed TAtomic α] [Embed TTop α] [Embed TExists α] [Embed TForall α] [HasToHprop α α]: TacticM (hstate' α) :=
  withMainContext do
        let target :=  (← getMainTarget).consumeMData
        let some (Q, R) := target.app2? ``himpl | throwError m!"{ target } not a xsimp goal"

        let st := hStateBasic.set_hlt (α := α) (st := hstate') Q.toHprop.toList hStateBasic.init
        let st := hStateBasic.set_hrt (α := α) (st := hstate') R.toHprop.toList st
        return st

def Meta.isDefEqAssign (e e' : Expr) := withMainContext do
  let mvarId ← getMainGoal
  mvarId.withContext do
    withAssignableSyntheticOpaque <| Meta.isDefEq e e'




class TIsDefEq (α : Type) (β : Type) where
  isDefEq (op : α) (op' : β) (isArgsEq : Bool) : TacticM Bool



partial def TIsDefEqSum {α β γ : Type} [TIsDefEq α γ] [TIsDefEq β γ] (x : Sum α β) (y : γ) (isArgsEq : Bool): TacticM Bool:=
  match x with
  | Sum.inl a => TIsDefEq.isDefEq a y isArgsEq
  | Sum.inr b => TIsDefEq.isDefEq b y isArgsEq

instance {α β γ: Type}  [TIsDefEq α γ] [TIsDefEq β γ] : TIsDefEq (Sum α β) γ where
  isDefEq x y isArgsEq := TIsDefEqSum x y isArgsEq

instance [Embed TEmp γ]: TIsDefEq TEmp γ where
  isDefEq x y isArgsEq :=
    match matchExpr y with
    | some TEmp.mk => return true
    | _            => return false

instance [Embed TTop γ]: TIsDefEq TTop γ where
  isDefEq x y isArgsEq :=
    match matchExpr y with
    | some TTop.mk => return true
    | _            => return false

instance [Embed TPure γ]: TIsDefEq TPure γ where
  isDefEq x y isArgsEq :=
  match matchExpr y with
    | some (TPure.mk e') => Meta.isDefEqAssign x.e e'
    | _                 => return false

instance [Embed TAtomic γ]: TIsDefEq TAtomic γ where
  isDefEq x y isArgsEq :=
    match matchExpr y with
    | some (TAtomic.mk e') => Meta.isDefEqAssign x.e e'
    | _                   => return false

instance [Embed TWand γ]: TIsDefEq TWand γ where
  isDefEq x y isArgsEq := do
    match matchExpr y with
    | some (TWand.mk) =>
      if ¬isArgsEq then return false
      return true
    | _               => return false

instance [Embed TStar γ]: TIsDefEq TStar γ where
  isDefEq x y isArgsEq := do
    match matchExpr y with
    | some (TStar.mk) =>
      if ¬isArgsEq then return false
      return true
    | _               => return false
instance [Embed TExists γ]: TIsDefEq TExists γ where
  isDefEq x y isArgsEq := do
    match matchExpr y with
    | some (TExists.mk n t) =>
      if ¬isArgsEq then return false
      Meta.isDefEqAssign x.t t
    | _               => return false

instance [Embed TForall γ]: TIsDefEq TForall γ where
  isDefEq x y isArgsEq := do
    match matchExpr y with
    | some (TForall.mk n t) =>
      if ¬isArgsEq then return false
      Meta.isDefEqAssign x.t t
    | _               => return false








partial def isArgsEq [TIsDefEq α α] (l l' : List (hprop α)) : TacticM Bool := do
match l, l' with
| [], [] => return true
| h::hs, h'::hs' => match h, h' with
  | .hop op args, .hop op' args'  => do
    let isArgsEq' ← isArgsEq args args'
    let eq₁ ← TIsDefEq.isDefEq op op' isArgsEq'
    let eq₂ ← isArgsEq hs hs'
    return eq₁ && eq₂
| _, _ => return false

def hprop.isDefEq [TIsDefEq α α] (h h' : (hprop α)) : TacticM Bool :=
  do
    match h, h' with
    | .hop op args, .hop op' args' =>
      if args.length != args'.length then return false
      else
      TIsDefEq.isDefEq op op' (←isArgsEq args args')

def findIdxInternal [TIsDefEq α α] (l : List (hprop α)) (h' : (hprop α)) : StateRefT ℕ (OptionT TacticM) (List (hprop α)) := do
  let h :: hs := l | failure
  if ← h.isDefEq h' then
    return hs
  else
    modify (· + 1)
    let hs' ← findIdxInternal hs h'
    return h :: hs'

def findIdx [TIsDefEq α α] (l : List (hprop α)) (h' : (hprop α)) : TacticM (Option (List (hprop α) × ℕ)) :=
  (findIdxInternal l h').run 0

def extractAtomic (op : α) [Embed (TAtomic) α]  : Option TAtomic :=
    match matchExpr op with
    | some atomic => some atomic
    | _           => none


def findPointerIdxInternal [Embed (TAtomic) α] (l : List (hprop α)) (p : Expr) : StateRefT ℕ TacticM (List (hprop α) × Expr):= do
  let h :: hs := l | throwError "not equal"
  try
    match h with
    | hprop.hop op _ =>
        let some (TAtomic.mk e) := extractAtomic op | throwError "not equal"
        match_expr e with
        | hsingle p' v' =>
          if p'.isMVar then throwError "not equal" else
          let .true <- withAssignableSyntheticOpaque <| isDefEq p' p | throwError "not equal"
          return (hs, v')
        | _ => throwError "not equal"
  catch _ =>
    modify (· + 1)
    let (hs', v') ← findPointerIdxInternal hs p
    return (h :: hs', v')

def findPointerIdx [Embed (TAtomic) α] (l : List (hprop α)) (p : Expr) : TacticM ((List (hprop α) × Expr) × ℕ) :=
(findPointerIdxInternal l p).run 0



def myAddGoal (expr : Expr) : TacticM Unit :=
withMainContext do
  let newGoal ← mkFreshExprMVar expr
  let goals ← getGoals
  match goals with
  | [] => throwError "no goals"
  | mainGoal :: goals => setGoals (mainGoal :: newGoal.mvarId! :: goals)


def myAddGoalLeft (expr : Expr) : TacticM Unit :=
withMainContext do
  let newGoal ← mkFreshExprMVar expr
  let goals ← getGoals
  setGoals (newGoal.mvarId! :: goals)

def mkAndExprs (es : List Expr) : MetaM Expr := do
  match es with
  | []      => return mkConst ``True
  | [e]     => return e
  | e :: es => do
    let rest ← mkAndExprs es
    return mkApp2 (mkConst ``And) e rest


def customHave (t : Expr) : TacticM Unit :=
  withMainContext do
    let name ← Lean.Meta.getUnusedUserName `h
    revExt.modifySSR (Lean.mkIdent name :: ·)
    let val ← mkSorry t (synthetic := true)
    liftMetaTactic fun mvarId => do
      let mvarIdNew ← mvarId.assert name t val
      let (_, mvarIdNew) ← mvarIdNew.intro1P
      return [mvarIdNew]


structure InstantiateState where
  old_fvars     : Array Expr
  fvars     : Array Expr
  i         : Nat

class TInstantiate (α : Type) (β : Type) where
  change_state (op : α) (inst_args : List (hprop β)) : StateRefT InstantiateState MetaM Unit
  instantiate (op : α) (inst_args : List (hprop β)) (subst : Expr) : StateRefT InstantiateState MetaM (hprop β)

partial def TInstantiateSumInstantiate {α β γ: Type} [TInstantiate α γ] [TInstantiate β γ]  (x : Sum α β) (y : List (hprop γ)) (subst : Expr) : StateRefT InstantiateState MetaM (hprop γ) :=
  match x with
  | Sum.inl a => TInstantiate.instantiate a y subst
  | Sum.inr b => TInstantiate.instantiate b y subst


partial def TInstantiateSumChangeState  {α β γ: Type} [TInstantiate α γ] [TInstantiate β γ] (x : Sum α β) (y : List (hprop γ)) : StateRefT InstantiateState MetaM Unit :=
  match x with
  | Sum.inl a => TInstantiate.change_state a y
  | Sum.inr b => TInstantiate.change_state b y


instance {α β : Type} [TInstantiate α γ] [TInstantiate β γ] : TInstantiate (Sum α β) γ where
  instantiate x y subst := TInstantiateSumInstantiate x y subst
  change_state x y := TInstantiateSumChangeState x y


instance [Embed TEmp γ]: TInstantiate TEmp γ where
  change_state x y := pure ( )
  instantiate x y _ _ _:= return hprop.hop (Embed.inj TEmp.mk) []

instance [Embed TTop γ]: TInstantiate TTop γ where
  change_state x y := pure ( )
  instantiate x y _ _ _:= return hprop.hop (Embed.inj TTop.mk) []

instance [Embed TPure γ]: TInstantiate TPure γ where
  change_state x y := pure ( )
  instantiate x y subst:=  do
  let InstantiateState ← get
  let fvars := InstantiateState.fvars
  return hprop.hop (Embed.inj (TPure.mk (x.e.instantiate (fvars.push subst)))) []
instance [Embed TAtomic γ]: TInstantiate TAtomic γ where
  change_state x y := pure ( )
  instantiate x y subst := do
  let InstantiateState ← get
  let fvars := InstantiateState.fvars
  return hprop.hop (Embed.inj (TAtomic.mk (x.e.instantiate (fvars.push subst)))) []
instance [Embed TWand γ]: TInstantiate TWand γ where
  change_state x y := pure ( )
  instantiate x y subst := do
    return hprop.hop (Embed.inj TWand.mk) y
instance [Embed TStar γ]: TInstantiate TStar γ where
  change_state x y := pure ( )
  instantiate x y subst := do
    return hprop.hop (Embed.inj TStar.mk) y

instance [Embed TExists γ]: TInstantiate TExists γ where
  change_state x y := do
    let InstantiateState ← get
    let fvars := InstantiateState.fvars
    let i := InstantiateState.i
    let new_fvars := fvars.push (Expr.bvar i)
    let new_i := i + 1
    modify fun st => { st with old_fvars := fvars, fvars := new_fvars, i := new_i }

  instantiate x y subst := do
    let InstantiateState ← get
    let fvars := InstantiateState.old_fvars
    let newE := x.t.instantiate (fvars.push subst)
    return hprop.hop (Embed.inj (TExists.mk x.n newE)) y

instance [Embed TForall γ]: TInstantiate TForall γ where
  change_state x y := do
    let InstantiateState ← get
    let fvars := InstantiateState.fvars
    let i := InstantiateState.i
    let new_fvars := fvars.push (Expr.bvar i)
    let new_i := i + 1
    modify fun st => { st with old_fvars := fvars, fvars := new_fvars, i := new_i }

  instantiate x y subst := do
    let InstantiateState ← get
    let fvars := InstantiateState.old_fvars
    let newE := x.t.instantiate (fvars.push subst)
    return hprop.hop (Embed.inj (TForall.mk x.n newE)) y


partial def InstantiateList [TInstantiate γ γ] (subst : Expr): List (hprop γ) → StateRefT InstantiateState MetaM (List (hprop γ))
| [] => return []
| h::hs => match h with
  | .hop op args => do
    TInstantiate.change_state op args
    let args' ← InstantiateList subst args
    let result ← TInstantiate.instantiate op args' subst
    return result :: (←InstantiateList subst hs)


partial def instantiate' [TInstantiate γ γ] (h : hprop γ) (subst : Expr) : StateRefT InstantiateState MetaM (hprop γ) :=
  match h with
  | hprop.hop op args => do
    TInstantiate.change_state op args
    let args' ← InstantiateList subst args
    let result ← TInstantiate.instantiate op args' subst
    return result

def hprop.instantiate [TInstantiate γ γ] (h : hprop γ) (subst : Expr) : MetaM (hprop γ) := do
  let initialState : InstantiateState := { old_fvars := #[], fvars := #[], i := 0 }
  let (result, _) ← (instantiate' h subst).run initialState
  return result

class Eval (α : Type) (β : Type) {hstate' : Type → Type} [TIsDefEq β β] [TInstantiate β β] [Inhabited β] [hStateBasic β hstate'] where
  evaluate (op : α) (h : hprop β) : StateRefT (hstate' β) TacticM Unit
  evaluateWand (op : α) (h₁ : hprop β) (h₂ : hprop β) : StateRefT (hstate' β) TacticM Unit
  evaluateR (op : α) (h : hprop β) : StateRefT (hstate' β) TacticM Unit
  evaluateLR (op : α) (h : hprop β) : StateRefT (hstate' β) TacticM Bool

partial def evalSum {α β γ: Type} {hstate' : Type → Type}  [hStateBasic γ hstate'] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ (hstate' := hstate') ] [Eval β γ (hstate' := hstate')] (x : Sum α β) (y : hprop γ) : StateRefT (hstate' γ) TacticM Unit :=
  match x with
  | Sum.inl a => Eval.evaluate a y
  | Sum.inr b => Eval.evaluate b y

partial def evalSumWand {α β γ: Type} [hStateBasic γ hstate'] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ ] [Eval α γ (hstate' :=hstate')] [Eval β γ (hstate' :=hstate')] (x : Sum α β) (y : hprop γ) (z : hprop γ) : StateRefT (hstate' γ) TacticM Unit :=
  match x with
  | Sum.inl a => Eval.evaluateWand a y z
  | Sum.inr b => Eval.evaluateWand b y z

partial def evalSumR {α β γ: Type} [hStateBasic γ hstate']  [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ (hstate' :=hstate')] [Eval β γ (hstate' :=hstate')] (x : Sum α β) (y : hprop γ) : StateRefT (hstate' γ) TacticM Unit :=
  match x with
  | Sum.inl a => Eval.evaluateR a y
  | Sum.inr b => Eval.evaluateR b y

partial def evalSumLR {α β γ: Type} [hStateBasic γ hstate'] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ (hstate' :=hstate')] [Eval β γ (hstate' :=hstate')] (x : Sum α β) (y : hprop γ) : StateRefT (hstate' γ) TacticM Bool :=
  match x with
  | Sum.inl a => Eval.evaluateLR a y
  | Sum.inr b => Eval.evaluateLR b y

instance {α β : Type}  [hStateBasic γ hstate'] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ (hstate' := hstate')]  [Eval β γ (hstate' := hstate')] : Eval (Sum α β) γ (hstate' := hstate') where
  evaluate x y := evalSum x y
  evaluateWand x y z := evalSumWand x y z
  evaluateR x y := evalSumR x y
  evaluateLR x y := evalSumLR x y

def helper (e : Expr) (name : Name) (isForall := false): TacticM Expr := withMainContext do
  let mvarId ← getMainGoal
  mvarId.withContext do
     let p ← mkSorry e (synthetic := true)
     let (p', mvarIdNew) ← MVarId.intro1P $ ← mvarId.assert name e p
     replaceMainGoal [mvarIdNew]
     if ¬isForall then
      revExt.modifySSR (Lean.mkIdent name :: ·)
     Pure.pure (mkFVar p')

/- #################### Proof reconstruction #################### -/

def sep : List hProp → hProp
| [] => emp
| [x] => x
| x :: xs => x ∗ sep xs


lemma sep_unfold : sep (x :: xs) = x ∗ sep xs :=
by
  cases xs <;> simp[sep, hstar_hempty_r]


partial def toSep (e : Expr) (isFromGo := false) : MetaM Expr := do
  match_expr e with
  | HStar.hStar _ _ _ _ h₁ h₂ => mkAppM ``sep #[ ←mkAppM ``List.append #[(←go h₁), (←go h₂)]]
  | HWand.hWand _ _ _ _ h₁ h₂ =>
    let lstNil ← mkAppOptM ``List.nil #[mkConst ``hProp]
    mkAppM ``sep #[ ←mkAppM ``List.cons #[←(mkAppM ``HWand.hWand #[←toSep h₁, ←toSep h₂]), lstNil]]
  | hexists _ j =>
    match j.consumeMData with
    | lam n tp bd binderInfo =>
    let lstNil ← mkAppOptM ``List.nil #[mkConst ``hProp]
    mkAppM ``sep #[ ←mkAppM ``List.cons #[←mkAppM ``hexists #[Lean.mkLambda n binderInfo tp (←(toSep bd))], lstNil]]
    | _ => panic! s!"{j} is not a valid existential quantifier"
  | hforall _ j =>
    match j.consumeMData with
    | lam n tp bd binderInfo =>
    let lstNil ← mkAppOptM ``List.nil #[mkConst ``hProp]
    mkAppM ``sep #[ ←mkAppM ``List.cons #[←mkAppM ``hforall #[Lean.mkLambda n binderInfo tp (←(toSep bd))], lstNil]]
    | _ => panic! s!"{j} is not a valid universal quantifier"
  | _ =>
    let .false := isFromGo | return e
    let lstNil ← mkAppOptM ``List.nil #[mkConst ``hProp]
    mkAppM ``sep #[ ←mkAppM ``List.cons #[e, lstNil]]
  where
go (e : Expr) : MetaM Expr := do
  match_expr e with
  | HStar.hStar _ _ _ _ h₁ h₂ =>  mkAppM ``List.append #[←(go h₁), ←(go h₂)]
  | _ =>
    let lstNil ← mkAppOptM ``List.nil #[mkConst ``hProp]
    mkAppM ``List.cons #[←toSep e (isFromGo := true), lstNil]

elab "sep_norm" : tactic => do
 withMainContext do
    let target :=  (← getMainTarget).consumeMData
    let some (Q, R) := target.app2? ``himpl | throwError m!"{ target } not a xsimp goal"
    let eqQ ← mkEq (←mkAppM ``himpl #[(←toSep Q), (←toSep R)]) target
    let mvarId ← getMainGoal

    let nameQ ← Lean.Meta.getUnusedUserName `hQ

    mvarId.withContext do
      let pQ ← mkFreshExprMVar eqQ
      let mvarIdQ ← mvarId.assert nameQ eqQ pQ
      replaceMainGoal [pQ.mvarId!,mvarIdQ]
    {|
      focus
        try simp[hstar_assoc, sep]
        try rfl

      intro sep_norm_eq
      rw[←sep_norm_eq]
      clear sep_norm_eq
      -- try simp only [List.append]
    |}


lemma init_proof_reconstruction (hl hr : hProp) : sep [] ∗ sep [] ∗ hl  ==> sep [] ∗ sep [] ∗ hr → hl ==> hr :=
by
   simp[sep]
   hsimp
   simp

/-  ========LHS=========   -/

lemma emp_left (hla hlw hr : hProp) (l' : List hProp) :
hla ∗ hlw ∗ sep l'  ==> hr → hla ∗ hlw ∗ sep (emp::l') ==> hr :=
by
  intro _
  simp[sep_unfold]
  hsimp
  assumption



lemma pure_left (hla hlw hr : hProp) (l : List hProp):
  (p -> (hla ∗ hlw ∗ sep l ==> hr)) ->
  (hla ∗ hlw ∗ sep (⌜p⌝ :: l) ==> hr) :=
by
  simp[sep,sep_unfold]
  intro _
  xsimp
  assumption

elab "apply_pure_left" : tactic => do
    let n <- fresh `n
    revExt.modifySSR (n :: ·)
    {| apply pure_left; intro $n:ident |}


lemma unpack_sep'' ( l l': List hProp):
sep l ∗ sep l' = sep (l ++ l') :=
by
  induction l with
  | nil => rw[sep]; hsimp
  | cons y ys ih => simp[←ih, sep_unfold]; hsimp


lemma unpack_sep (l l': List hProp):
  sep (l' ++ l) = sep (sep l' :: l) :=
by
  simp[unpack_sep'', sep_unfold]



lemma exists_left (hla hlw hr : hProp) (l: List hProp):
  (∀ x, hla ∗ hlw ∗ sep ((j x) :: l) ==> hr)  →
  hla ∗ hlw ∗ sep ((hexists j) :: l) ==> hr :=
by
    simp[sep, sep_unfold]
    intro H
    xsimp_start
    xsimp_step
    xsimp_step
    erw [@hstar_assoc]
    apply xsimp_l_hexists
    intro x_1
    simp[XSimp]
    hsimp
    erw [@hstar_comm_assoc]
    apply H


elab "apply_exists_left" x:ident : tactic => do
      revExt.modifySSR (x :: ·)
      {| apply exists_left; intro $x:term; simp only [←unpack_sep]|}


lemma acc_wand_left (hla hr : hProp) (l l': List hProp) :
  hla ∗ sep (x :: l') ∗ sep l ==> hr  →
  hla ∗ sep l' ∗ sep (x :: l) ==> hr :=
by
  intro H
  simp[sep, sep_unfold] at *
  xsimp_start; xsimp_l_start'

lemma acc_other_left (hlw hr : hProp) (l l': List hProp) :
   sep (x :: l') ∗ hlw ∗ sep l ==> hr  →
   sep l' ∗ hlw ∗ sep (x :: l) ==> hr :=
by
  intro H
  simp[sep, sep_unfold] at *
  xsimp_start; xsimp_l_start'


lemma keep_wand_left (hlt hr : hProp) (l l': List hProp) :
   sep (x :: l') ∗ sep l ∗ hlt ==> hr  →
   sep l' ∗ sep (x :: l) ∗ hlt ==> hr :=
by
  intro H
  simp[sep, sep_unfold] at *
  xsimp_start; xsimp_l_start'


lemma hwand_nil_left :
  hla ∗ sep l' ∗ sep (b ++ l) ==> hr  →
  hla ∗  sep ((sep [] -∗ sep b) :: l') ∗ sep l ==> hr  :=
by
  intro H
  rw[←unpack_sep''] at H
  simp[sep, sep_unfold]
  hsimp
  xsimp_start; xsimp_l_start'

lemma hwand_emp_left :
  hla ∗ sep l' ∗ sep (b ++ l) ==> hr  →
  hla ∗  sep ((sep [emp] -∗ sep b) :: l') ∗ sep l ==> hr  :=
by
  intro H
  rw[←unpack_sep''] at H
  simp[sep, sep_unfold]
  hsimp
  xsimp_start; xsimp_l_start'


lemma list_represent {α : Type} (l : List α) (i :ℕ) :
 l = List.take i l ++ l[i]?.toList ++ List.drop (i + 1) l :=
by
  simp[←List.drop_eq_getElem?_toList_append, List.take_append_drop ]

lemma hwand_process_cancel_left (i j : ℕ ) (l l' : List hProp) (H : hProp) : (l[i]? = l'[j]?) →
 (sep (l'.eraseIdx j) ∗ sep ((sep (l.eraseIdx i) -∗ sep lr) :: hs) ∗ hlt ==> H) →
 (sep l' ∗ sep ((sep l -∗ sep lr) :: hs) ∗ hlt  ==> H) :=
  by
    intro Heq HH
    rw[list_represent l i]
    rw[list_represent l' j]
    simp[←unpack_sep'', sep_unfold, Heq]
    simp[List.eraseIdx_eq_take_drop_succ] at HH
    simp[←unpack_sep'', sep_unfold, Heq] at HH
    xsimp_start
    repeat' xsimp_step
    simp[XSimp]
    simp[hstar_hempty_r,hstar_hempty_l]
    have eq: (hlt ∗ sep hs ∗ sep (List.drop (j + 1) l') ∗ sep (List.take j l')) ∗
    (sep (List.take i l) ∗ sep (List.drop (i + 1) l)) -∗ sep lr = (sep (List.take j l') ∗ sep (List.drop (j + 1) l')) ∗
    (((sep (List.take i l) ∗ sep (List.drop (i + 1) l)) -∗ sep lr) ∗ sep hs) ∗ hlt :=
    by simp only [hstar_assoc, hstar_comm, ←hstar_assoc]
    rw[eq]
    apply HH


lemma hwand_process_emp_left (i: ℕ) (l : List hProp) (H : hProp) : (l[i]? =  some emp) →
 (hla ∗ sep ((sep (l.eraseIdx i) -∗ sep lr) :: hs) ∗ hlt ==> H) →
 (hla ∗ sep ((sep l -∗ sep lr) :: hs) ∗ hlt  ==> H) :=
  by
    intro Heq HH
    rw[list_represent l i]
    simp[←unpack_sep'', sep_unfold, Heq]
    simp[List.eraseIdx_eq_take_drop_succ] at HH
    simp[←unpack_sep'', sep_unfold, Heq] at HH
    xsimp_start
    repeat' xsimp_step
    simp[XSimp]
    simp[hstar_hempty_r,hstar_hempty_l]
    hsimp
    have eq: hlt ∗ sep hs ∗ hla ∗ (sep (List.take i l) ∗ sep (List.drop (i + 1) l)) -∗ sep lr
     = hla ∗ (((sep (List.take i l) ∗ sep (List.drop (i + 1) l)) -∗ sep lr) ∗ sep hs) ∗ hlt :=
    by
        simp only [hstar_assoc, hstar_comm]; rw [hstar_comm hla _]
        rw [← hstar_assoc]; rw [hstar_comm hla _]; simp[hstar_assoc]
    rw[eq]
    apply HH

lemma helper_star : a ∗ b ∗ c ∗ d = b ∗ c ∗ d ∗ a :=
by
  nth_rewrite 2 [←hstar_assoc]
  nth_rewrite 2 [←hstar_assoc]
  simp only [hstar_assoc, hstar_comm]



lemma hwand_move_empty_left (l' l'': List hProp) (H : hProp) :
 (sep [] ∗ sep hs ∗ sep (l' ++ lr ++ l'') ==> H) →
 (sep l' ∗ sep ((sep [] -∗ sep lr) :: hs) ∗ sep l'' ==> H) :=
  by
    intro HH
    simp[←unpack_sep'', sep_unfold]
    simp[List.eraseIdx_eq_take_drop_succ] at HH
    simp[←unpack_sep'', sep_unfold] at HH
    xsimp_start
    repeat' xsimp_step
    simp[hstar_hempty_r,hstar_hempty_l]
    simp[sep, hstar_hempty_r,hstar_hempty_l] at HH
    have eq: sep hs ∗ sep l' ∗ sep lr ∗ sep l''
     =  sep l'' ∗ sep hs ∗ sep l' ∗ sep lr  := by simp[helper_star]
    rw[←eq]
    apply HH

/- ========== RHS ========= -/

lemma emp_right (hl hra hrg : hProp) (l' : List hProp) :
  hl ==> hra ∗ hrg ∗ sep l' → hl ==> hra ∗ hrg ∗ sep (emp :: l') :=
by
  intro _
  simp[sep_unfold]
  hsimp
  assumption


lemma pure_right (hl hra hrg : hProp) (l' : List hProp) :
  hl ==> hra ∗ hrg ∗ sep l' → p →
  hl ==> hra ∗ hrg ∗ sep (⌜p⌝ :: l') :=
by
  intro _ _
  simp[sep_unfold]
  xsimp
  assumption
  assumption


lemma hwand_same_right (hl hra hrg : hProp) (l' : List hProp) :
  hl ==> hra ∗ hrg ∗ sep l' →
  hl ==> hra ∗ hrg ∗ sep ((h -∗ h) :: l') :=
by
  intro _
  simp[sep_unfold]
  xsimp
  assumption



lemma keep_right (hl hrg : hProp) (l' l : List hProp) :
  hl ==> sep (h :: l) ∗ hrg ∗ sep l' →
  hl ==> sep l ∗ hrg ∗ sep (h :: l') :=
by
  intro H
  simp[sep, sep_unfold] at *
  xsimp_start; xsimp_l_start'

lemma set_hrg_right (hl hra : hProp) (l': List hProp) :
  hl ==> hra ∗ sep [⊤] ∗ sep l' →
  hl ==> hra ∗ sep [] ∗ sep (⊤ :: l') :=
by
  intro H
  simp[sep, sep_unfold, hstar_hempty_l, hstar_hempty_r] at *
  assumption

lemma process_cancel_right (i j : ℕ ) (l l' : List hProp)  : (l[i]? = l'[j]?) →
 ( sep (l'.eraseIdx j) ∗ sep [] ∗ sep []  ==> hra ∗ hrg ∗(sep (l.eraseIdx i))) →
 ( sep l' ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep l) :=
  by
    intro Heq HH
    rw[list_represent l i]
    rw[list_represent l' j]
    simp[←unpack_sep'', sep_unfold, Heq]
    simp[List.eraseIdx_eq_take_drop_succ] at HH
    simp[←unpack_sep'', sep_unfold, Heq] at HH
    xsimp_start
    repeat' xsimp_step
    simp[hstar_hempty_r,hstar_hempty_l, OfNat.ofNat]
    have eq : (sep (List.take j l') ∗ sep (List.drop (j + 1) l')) ∗ sep [] ∗ sep []
              = sep (List.take j l') ∗ sep (List.drop (j + 1) l') ∗ sep [] ∗ sep [] := by hsimp
    rw[←eq]
    apply HH


lemma process_cancel_right_ (j : ℕ ) (l l' : List hProp)  : (some h = l'[j]?) →
 ( sep (l'.eraseIdx j) ∗ sep [] ∗ sep []  ==> hra ∗ hrg ∗ sep l) →
 ( sep l' ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep (h :: l)) :=
  by
    intro Heq HH
    rw[list_represent (h :: l) 0]
    rw[list_represent l' j]
    simp[←unpack_sep'', sep_unfold, Heq]
    simp[List.eraseIdx_eq_take_drop_succ] at HH
    simp[←unpack_sep'', sep_unfold, Heq] at HH
    xsimp_start
    repeat' xsimp_step
    simp[hstar_hempty_r,hstar_hempty_l, OfNat.ofNat]
    have eq : (sep (List.take j l') ∗ sep (List.drop (j + 1) l')) ∗ sep [] ∗ sep []
              = sep (List.take j l') ∗ sep (List.drop (j + 1) l') ∗ sep [] ∗ sep [] := by hsimp
    rw[←eq]
    apply HH
lemma set_hrg_keep_top_right (hl hra : hProp) (l' : List hProp) :
  hl ==> hra ∗ sep [⊤] ∗ sep l' →
  hl ==> hra ∗ sep [⊤] ∗ sep (⊤ :: l') :=
by
  intro H
  simp[sep, sep_unfold] at *
  xsimp_start; xsimp_l_start'
  apply himpl_htop_r

lemma hexists_right α (x : α) hl hra hrg l j :
  hl ==> hra ∗  hrg ∗  sep (j x :: l) ->
  hl ==> hra ∗  hrg ∗  sep ((hexists j) :: l) := by
  simp[sep, sep_unfold]
  xsimp_l_start'
  apply himpl_hexists_r
  sdone


elab "apply_exists_right" x:ident : tactic => withMainContext do
    let gs <- getUnsolvedGoals
    let [g, ex] <- gs[0]!.applyConst `hexists_right | throwError "eApplyAndName: should be two goals"
    let nm <- fresh (`xsimp ++ x.getId)
    ex.setTag nm.getId
    ex.setUserName nm.getId
    setGoals $ g :: gs.tail


lemma cancel_same_hsingle_right (i : ℕ ) (v1 : val):
  (l'[i]? = some (p ~~> v1)) →
  sep (l'.eraseIdx i) ∗ Hlw ∗ Hlt ==> Hra ∗ Hrg ∗ sep l →
  v1 = v2 →
  sep (l') ∗ Hlw ∗ Hlt ==> Hra ∗ Hrg ∗ sep ((p ~~> v2) :: l) := by
  intro H H' eq
  rw[list_represent l' i]
  simp[←unpack_sep'', sep_unfold]
  simp[List.eraseIdx_eq_take_drop_succ] at H'
  simp[H, sep]
  xsimp
  assumption
  simp[OfNat.ofNat]
  simp[←unpack_sep''] at H'
  have hh: (sep (List.take i l') ∗ sep (List.drop (i + 1) l')) ∗ Hlw ∗ Hlt
  =  sep (List.take i l') ∗ sep (List.drop (i + 1) l') ∗ Hlw ∗ Hlt := by hsimp
  simp[←hh]
  apply H'

/- lhs rhs -/

lemma htop_left_right :
  Hla ∗  sep [] ∗  sep []  ==> sep [] ∗ sep [⊤] ∗ sep [] := by
  simp[sep, hstar_hempty_l, hstar_hempty_r]
  apply himpl_htop_r

lemma hwand_hfalse_left_right :
 Hla ∗ sep [] ∗ sep [] ==> sep [sep [⌜False⌝] -∗ sep l] ∗ sep [] ∗ sep [] := by
  simp[sep]
  xsimp_lr_start
  srw hwand_equiv
  sby apply himpl_hstar_hpure_l


lemma hwand_left_right :
  sep [] ∗ sep [] ∗ sep (l₁ ++ l) ==> sep [] ∗ sep [] ∗ sep l₂ ->
  sep l ∗ sep [] ∗ sep [] ==> sep [sep l₁ -∗ sep l₂] ∗ sep [] ∗ sep [] := by
  simp[←unpack_sep'', sep, hstar_hempty_l, hstar_hempty_r]
  intro _
  xsimp
  assumption

lemma refl_left_right : h ∗ sep [] ∗ sep [] ==> h ∗ sep [] ∗ sep [] := by xsimp

lemma final_left_right : h ==> h := by xsimp

elab "apply_refl_left_right"  : tactic => withMainContext do
      withAssignableSyntheticOpaque {| try simp only [heapSimp]
                                       try dsimp
                                       apply refl_left_right |}

lemma hforall_left_right :
  (forall x, hla ∗ sep [] ∗ sep []   ==> sep [] ∗ sep [] ∗ sep [J x]) ->
  hla ∗ sep [] ∗ sep []  ==> sep [(hforall J)] ∗ sep [] ∗ sep [] := by
  simp[sep]
  xsimp_lr_start=>?
  apply himpl_hforall_r=> ?
  sdone

elab "apply_hforall_left_right" x:ident : tactic => do
      {| apply hforall_left_right; intro $x:term; simp only [←unpack_sep]|}



elab "apply_script" : tactic => do
  let some decl ← getDeclName? | throwError "error with lemma name"
  let script ← tacticScriptRef.get
  let some arr := script.get? decl | throwError "no proof for that lemma"
  let some currentArray := (← currentPositionInTacticScriptRef.get).get? decl | throwError "current position error"

  trace[xsimp] m!" contains {arr[currentArray]! } "
  for tac in arr[currentArray]! do
      evalTactic tac
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl (currentArray + 1))




macro "my_simp" : tactic => `(tactic|
(
  focus
      try rfl
      try simp only [List.eraseIdx, List.append]
      try (simp; rfl)
  try simp only [List.eraseIdx, List.append]
  )
)

/-- Default `evaluateWand` implementation shared by TPure, TAtomic, TTop, TWand, TExists, TForall.
    Tries to cancel h₁ against an accumulated LHS atom; otherwise keeps the wand. -/
def evaluateWandDefault [Embed TWand α] [Embed TStar α] [TIsDefEq α α] [hStateBasic α hstate']
    (h₁ h₂ : hprop α) : StateRefT (hstate' α) TacticM Unit := do
  let hState ← get
  let h := hprop.hop (Embed.inj TWand.mk) [h₁, h₂]
  let hs := (hStateBasic.get_hlw hState).tail
  let .some (newHla, j) ← findIdx (hStateBasic.get_hla hState) h₁
        |
          hla.set (h :: (hStateBasic.get_hla hState))
          hlw.set hs
          tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
  hla.set []
  hlw.set hs
  hlt.set (newHla ++ h₂.toList ++ (hStateBasic.get_hlt hState))
  tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left 0 $(Lean.Syntax.mkNumLit (toString j)); my_simp; apply hwand_move_empty_left)))

instance  [Embed TStar γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [hStateBasic γ hstate'] : Eval TEmp γ (hstate' := hstate') where
  evaluate x h:=
  do
    let hState ← get
    hlt.set (hStateBasic.get_hlt hState).tail
    tacticScript.push (← `(tacticSeq| apply emp_left))
  evaluateWand x h₁ h₂ :=
  do
    let hState ← get
    hla.set (hStateBasic.get_hla hState)
    hlw.set (hStateBasic.get_hlw hState)
    hlt.set (h₂.toList ++ hStateBasic.get_hlt hState)
    tacticScript.push ((← `(tacticSeq| apply hwand_emp_left)))

  evaluateR x h :=
  do
    let hState ← get
    let hs := (hStateBasic.get_hrt hState).tail
    hrt.set hs
    tacticScript.push (← `(tacticSeq| apply emp_right))

  evaluateLR x h :=
  do
    tacticScript.push (← `(tacticSeq| try apply final_left_right))
    return true


instance   [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [hStateBasic γ hstate']: Eval TPure γ (hstate' := hstate') where
  evaluate x h :=
  do
    let hState ← get
    customHave x.e
    hlt.set (hStateBasic.get_hlt hState).tail
    tacticScript.push ( (← `(tacticSeq| apply_pure_left)))
  evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
  evaluateR x h :=
  do
    let hState ← get
    let hs := (hStateBasic.get_hrt hState).tail
    myAddGoal x.e
    hrt.set hs
    tacticScript.push (← `(tacticSeq| apply pure_right))

  evaluateLR x h :=
  do
    tacticScript.push (← `(tacticSeq| try apply final_left_right))
    return true






instance  [TIsDefEq γ γ] [Embed TEmp γ] [Embed TWand γ] [Embed TStar γ] [TInstantiate γ γ] [Inhabited γ] [hStateBasic γ hstate']: Eval TStar γ (hstate' := hstate') where
   evaluate x h:= return ( )
   evaluateWand x h₁ h₂ :=
    do
        let hState ← get
        let h := hprop.hop (Embed.inj (TWand.mk)) [h₁, h₂]
        let hs := (hStateBasic.get_hlw hState).tail

        let mut l₁ := []
        let mut hlaCurrent := (hStateBasic.get_hla hState)
        let mut current : ℕ := 0

        let l := h₁.toList

        for el in l do
          if ←(hprop.isDefEq el (hprop.hop (Embed.inj TEmp.mk) [])) then tacticScript.push ((← `(tacticSeq| apply hwand_process_emp_left $(Lean.Syntax.mkNumLit (toString current)); my_simp))); continue
          let .some (hlaNew, j) ← findIdx hlaCurrent el  | l₁ := el :: l₁; current := current + 1
          hlaCurrent := hlaNew
          tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left $(Lean.Syntax.mkNumLit (toString current)) $(Lean.Syntax.mkNumLit (toString j)); my_simp)))
        l₁ := l₁.reverse
        match l₁ with
        | [] =>
          hla.set []
          hlw.set hs
          hlt.set (hlaCurrent ++ h₂.toList ++ (hStateBasic.get_hlt hState))
          tacticScript.push ((← `(tacticSeq| apply hwand_move_empty_left)))
        | [x] =>
          hla.set ((.hop (Embed.inj TWand.mk) [x, h₂]) :: hlaCurrent)
          hlw.set hs
          tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
        | _ =>
          hla.set ((.hop (Embed.inj TWand.mk) [(hprop.hop (Embed.inj TStar.mk) l₁), h₂]) :: hlaCurrent)
          hlw.set hs
          tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
   evaluateR x h := do return ( )
   evaluateLR x h := do return true



def ExprHandler (α : Type) (hstate' : Type → Type) := Expr → (hprop α) -> StateRefT (hstate' α) TacticM (Option Unit)


class HasExprHandlers (γ : Type)  (hstate' : Type → Type) where
  handlersLeft : List (ExprHandler γ hstate')
  handlersRight : List (ExprHandler γ hstate')

def hsingleHandler  [Embed TAtomic γ] [hStateBasic γ hstate']: ExprHandler γ hstate' := fun e h=> do
    match_expr e with
    | hsingle p v =>
      let hState ← get
      let hs := (hStateBasic.get_hrt hState).tail
      if p.isMVar then
            hra.set (h :: (hStateBasic.get_hra hState))
            hrt.set hs
            tacticScript.push (← `(tacticSeq| apply keep_right))
          else
            try
              let ((newHla, v'),i) ← findPointerIdx (hStateBasic.get_hla hState) p
              hla.set newHla
              hrt.set hs
              tacticScript.push (← `(tacticSeq| apply cancel_same_hsingle_right $(Lean.Syntax.mkNumLit (toString i)) _ (by rfl) <;> xsimp_hsingle_discharge ))
              let eq ← mkEq v v'
              myAddGoalLeft eq
              {|
                first
                | focus
                    xsimp_hsingle_discharge
                    done
                | xsimp_hsingle_discharge; rotate_left
              |}
            catch _ =>
              hra.set (h :: (hStateBasic.get_hra hState))
              hrt.set hs
              tacticScript.push (← `(tacticSeq| apply keep_right))
      return some ( )
    | _ => return none

def protectHandler [hStateBasic γ hstate'] : ExprHandler γ hstate' := fun e h => do
    match_expr e with
    | protect _ =>
      let hState ← get
      let hs := (hStateBasic.get_hrt hState).tail
      hra.set (h :: (hStateBasic.get_hra hState))
      hrt.set hs
      tacticScript.push (← `(tacticSeq| apply keep_right))
      return some ( )
    | _ => return none

instance [Embed TAtomic γ]  [hStateBasic γ hstate'] : HasExprHandlers γ hstate' where
  handlersLeft := []
  handlersRight := [hsingleHandler, protectHandler]


def runHandlersLeft [hStateBasic γ hstate'] {γ: Type} [HasExprHandlers γ hstate'] (e : Expr) (h : hprop γ)
    : StateRefT (hstate' γ) TacticM Bool := do
  for handler in HasExprHandlers.handlersLeft do
    match ← handler e h with
    | some _ => return true
    | none => continue
  return false

def runHandlersRight { γ: Type} [HasExprHandlers γ hstate'] (e : Expr) (h : hprop γ)
    : StateRefT (hstate' γ) TacticM Bool := do
  for handler in HasExprHandlers.handlersRight do
    match ← handler e h with
    | some _ => return true
    | none => continue
  return false

instance  [ToExprT γ][Embed TAtomic γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [hStateBasic γ hstate'] : Eval TAtomic γ (hstate' := hstate') where
   evaluate x h:=
   do
    let hState ← get
    let handled ← runHandlersLeft (γ := γ) x.e h
    if ¬handled then
        hla.set (h :: (hStateBasic.get_hla hState))
        hlt.set (hStateBasic.get_hlt hState).tail
        tacticScript.push ((← `(tacticSeq| apply acc_other_left)))
        trace[xsimp] "atomic end"
   evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
   evaluateR x h := do
      let hState ← get
      let hs := (hStateBasic.get_hrt hState).tail
      let e := x.e

      if e.isMVar then
        hra.set (h :: (hStateBasic.get_hra hState))
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply keep_right))
      else
        let handled ← runHandlersRight e h
        if ¬handled then
        /- | _ =>-/
          let .some (hlaNew, i) ← findIdx (hStateBasic.get_hla hState) h
            |
              hra.set (h :: (hStateBasic.get_hra hState))
              hrt.set hs
              tacticScript.push (← `(tacticSeq| apply keep_right))
          hla.set hlaNew
          hrt.set hs
          tacticScript.push (← `(tacticSeq| apply process_cancel_right_ $(Lean.Syntax.mkNumLit (toString i)) ; my_simp))
   evaluateLR x h := do
    let hState ← get
    trace[xsimp] "LR atomic"
    let e := x.e
    if e.isMVar then
      trace[xsimp] "Mvar"
      Lean.MVarId.assign e.mvarId! (←(hprop.hop (Embed.inj TStar.mk) (hStateBasic.get_hla hState) |>.toExpr))
      hla.set []
      hra.set []
      hrg.set false
      tacticScript.push (← `(tacticSeq| apply_refl_left_right))
    return true



instance  [Embed TTop γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [hStateBasic γ hstate'] : Eval TTop γ (hstate' := hstate') where
   evaluate x h :=
   do
     let hState ← get
     hla.set (h :: (hStateBasic.get_hla hState))
     hlt.set (hStateBasic.get_hlt hState).tail
     trace[xsimp] "top end"
     tacticScript.push ((← `(tacticSeq| apply acc_other_left)))
   evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
   evaluateR x h :=
   do
      let hState ← get
      let hs := (hStateBasic.get_hrt hState).tail

      let top := hprop.hop (Embed.inj TTop.mk) []
      match (hStateBasic.get_hrg hState) with
      | false =>
        hrg.set true
        hrt.set hs

        tacticScript.push (← `(tacticSeq| apply set_hrg_right))

        let mut hrtCurrent := hs
        let mut hlaCurrent := (hStateBasic.get_hla hState)
        repeat do
          let .some (hrtNew, i) ← findIdx hrtCurrent top | break
          let .some (hlaNew, j) ← findIdx hlaCurrent top | break
          hrtCurrent := hrtNew
          hlaCurrent := hlaNew
          tacticScript.push (← `(tacticSeq| apply process_cancel_right $(Lean.Syntax.mkNumLit (toString i)) $(Lean.Syntax.mkNumLit (toString j)) ; my_simp))
        hla.set hlaCurrent
        hrt.set hrtCurrent

      | true  =>
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply set_hrg_keep_top_right))
   evaluateLR x h := do
      tacticScript.push (← `(tacticSeq| try apply final_left_right))
      return true

def hprop.isPureFalse? [Embed TPure γ] (h₁ : hprop γ) : Bool :=
  match h₁ with
  | .hop op _  =>
    match matchExpr op with
    | some (TPure.mk e) => e.isConstOf ``False
    | _ => false


instance  [Embed TPure γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [hStateBasic γ hstate']: Eval TWand γ (hstate' := hstate') where
   evaluate x h :=
   do
     let hState ← get
     hlw.set (h :: (hStateBasic.get_hlw hState))
     hlt.set (hStateBasic.get_hlt hState).tail
     tacticScript.push ( (← `(tacticSeq| apply acc_wand_left)))
   evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
   evaluateR x h := do
      let hState ← get
      let hs := (hStateBasic.get_hrt hState).tail
      let (h₁, h₂) := match h with
        | .hop _ args => (args[0]!, args[1]!)

      if ← h₁.isDefEq h₂ then
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply hwand_same_right))
      else
        hra.set (h :: (hStateBasic.get_hra hState))
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply keep_right))
   evaluateLR x h := do
        let hState ← get
        let (h₁, h₂) := match h with
          | .hop _ args => (args[0]!, args[1]!)


        if h₁.isPureFalse? then
          hla.set []
          hra.set []
          tacticScript.push (← `(tacticSeq| apply hwand_hfalse_left_right))
          return true
        else
          hlt.set (h₁.toList ++ (hStateBasic.get_hla hState))
          hla.set []
          hrt.set (h₂.toList)
          hra.set []
          tacticScript.push (← `(tacticSeq| apply hwand_left_right))
          return false

instance  [TInstantiate γ γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [Inhabited γ] [hStateBasic γ hstate'] : Eval TExists γ (hstate' := hstate') where
   evaluate x h:=
   do
    let hState ← get
    let new_name ← Lean.Meta.getUnusedUserName x.n
    let freshVar ← helper x.t new_name
    let arg := match h with
      | .hop op args => args[0]!
    let h' ← arg.instantiate freshVar


    hlt.set (h'.toList ++ (hStateBasic.get_hlt hState).tail)
    tacticScript.push ((← `(tacticSeq| apply_exists_left $(Lean.mkIdent new_name))))
   evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
   evaluateR x h := do
      let hState ← get
      let hs := (hStateBasic.get_hrt hState).tail

      let name := x.n
      let tp := x.t
      let hp := match h with
        | .hop op args => args[0]!

      let mvarId ← getMainGoal
      let hints <- hintExt.getSSR
      match hints with
      | [] =>
        let p ← mvarId.withContext do mkFreshExprMVar tp
        hrt.set ((←hp.instantiate p).toList ++ hs)
        tacticScript.push (← `(tacticSeq| apply_exists_right $(Lean.mkIdent name)))
      | hint :: hints' =>
        hintExt.setSSR hints'
        match hint with
          | `(hint| ?) =>
            let p ← mvarId.withContext do mkFreshExprMVar tp
            hrt.set ((←hp.instantiate p).toList ++ hs)
            tacticScript.push (← `(tacticSeq| apply_exists_right $(Lean.mkIdent name)))
          | `(hint| $t:term) =>
            let tExpr ← Elab.Term.elabTerm t none
            hrt.set ((←hp.instantiate tExpr).toList ++ hs)
            tacticScript.push (← `(tacticSeq| apply hexists_right _ $t ))
          | _ => throwError "xsimp_r_hexists_apply_hints: @ unreachable"
   evaluateLR x h := do
      tacticScript.push (← `(tacticSeq| try apply final_left_right))
      return true

instance  [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [hStateBasic γ hstate']: Eval TForall γ (hstate' := hstate') where
   evaluate x h:=
   do
     let hState ← get
     hla.set (h :: (hStateBasic.get_hla hState))
     hlt.set (hStateBasic.get_hlt hState).tail
     trace[xsimp] "top end"
     tacticScript.push ((← `(tacticSeq| apply acc_other_left)))
   evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
   evaluateR x h := do
      let hState ← get
      let hs := (hStateBasic.get_hrt hState).tail

      let .some (hlaNew, i) ← findIdx (hStateBasic.get_hla hState) h
        |
          hra.set (h :: (hStateBasic.get_hra hState))
          hrt.set hs
          tacticScript.push (← `(tacticSeq| apply keep_right))
      hla.set hlaNew
      hrt.set hs
      tacticScript.push (← `(tacticSeq| apply process_cancel_right 0 $(Lean.Syntax.mkNumLit (toString i)) ; my_simp))

      trace[xsimp] "RHS step"
   evaluateLR x h := do
      let n := x.n
      let tp := x.t
      let hp := match h with
        | .hop op args => args[0]!

      trace[xsimp] "forall"
      let new_name ← Lean.Meta.getUnusedUserName n
      let freshVar ← helper tp new_name (isForall := true)
      let h' ← hp.instantiate freshVar
      hra.set []
      hrt.set h'.toList
      trace[xsimp] "forall end"
      tacticScript.push (← `(tacticSeq| apply_hforall_left_right $(Lean.mkIdent new_name)))
      return false


partial def hStateL  [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [hStateBasic α hstate'] [Eval α α (hstate' := hstate')] [Embed TWand α] : StateRefT (hstate' α) TacticM Unit := do
  trace[xsimp] "LHS"
  let hState ← get
  match hStateBasic.get_hlt hState with
  | h::hs =>
    match h with
    | .hop op _ =>
      Eval.evaluate op h
  | [] =>
    match hStateBasic.get_hlw hState with
    | h :: hs =>
      match h with
      | .hop op args =>
        match matchExpr op with
        | some TWand.mk =>
          let h₁ := args[0]!
          let h₂ := args[1]!
          match h₁ with
          | .hop op _ =>
            Eval.evaluateWand op h₁ h₂
            --- return ( )
        | _ => throwError "1xsimp_step_l: @ unreachable"
    | [] => return
  hStateL



partial def hStateR   [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [hStateBasic α hstate'] [Eval α α (hstate' := hstate')] [Embed TWand α] : StateRefT (hstate' α) TacticM Unit := do
  let hState ← get
  trace[xsimp] "RHS start"
  match (hStateBasic.get_hlw hState), (hStateBasic.get_hlt hState), (hStateBasic.get_hrt hState) with
  | [], [], h::hs =>
    match h with
    | .hop op _ =>
      Eval.evaluateR op h
  | [], [], []  => return
  | _,  _,  _   => throwError "r2:not implemented"
  trace[xsimp] "RHS end"
  hStateR


partial def hStateLR   [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [hStateBasic α hstate'] [Eval α α (hstate' := hstate')] [Embed TWand α] : StateRefT (hstate' α) TacticM Bool := do
  trace[xsimp] "LR"
  let hState ← get
  match hStateBasic.get_hrg hState with
  | true =>
    match hStateBasic.get_hra hState with
    | [] =>
      hla.set []
      hrg.set false
      tacticScript.push (← `(tacticSeq| apply htop_left_right))
      return true
    | _  => return true
  | false =>
    match hStateBasic.get_hra hState with
    | [] =>
      tacticScript.push (← `(tacticSeq| try apply final_left_right))
      return true
    | [h] =>
      match h with
      | .hop op _ =>
        Eval.evaluateLR op h
    | _ =>
        tacticScript.push (← `(tacticSeq| try apply final_left_right))
        return true


def addToHyp (expr : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let g ← goal.getType
  let g' := expr
  let hypType ← mkEq g' g
  let pfGoal ← mkFreshExprMVar hypType
  let hname ← mkFreshUserName `h
  let mvarId ← goal.assert hname hypType pfGoal
  replaceMainGoal  [pfGoal.mvarId!,mvarId]

open Lean Meta Elab.Tactic

def hStateSteps  [TIsDefEq α α] [TInstantiate α α] [Inhabited α]   [hStateBasic α hstate'] [Eval α α (hstate' := hstate')]  [Embed TWand α] : StateRefT (hstate' α) TacticM Unit := do
  let mut done? := false
  -- hStateL -- delete this
  while ¬ done? do
    hStateL
    hStateR
    done? <- hStateLR


def IsEmptyList (l : List α) : Bool :=
  match l with
  | [] => true
  | _  => false


partial def hMain (γ : Type)  [TIsDefEq γ γ] [TInstantiate γ γ] [ToExprT γ] [Inhabited γ] [hStateBasic γ hstate'] [Eval γ γ (hstate' := hstate')] [Embed TForall γ] [Embed TExists γ] [Embed TTop γ] [Embed TAtomic γ] [Embed TPure γ] [Embed TEmp γ] [Embed TWand γ]  [Embed TStar γ] [HasToHprop γ γ]: TacticM Unit :=
 withMainContext do
  let m :hstate' γ ← getEntailment
  let (_, mNew) ← hStateSteps.run m

  let some decl ← getDeclName? | throwError "error with lemma name"
  tacticScriptRef.modify (fun m => m.insert decl ((m.getD decl #[]).push (hStateBasic.get_tacticScript mNew)))
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)

  match hStateBasic.get_hla mNew, hStateBasic.get_hlw mNew, hStateBasic.get_hlt mNew, hStateBasic.get_hra mNew, hStateBasic.get_hrg mNew, hStateBasic.get_hrt mNew with
  | [], [], [], [], false, [] => addToHyp (Lean.mkConst ``True)
  | _, _, _, _, _, _ =>
    let leftExpr ← hprop.hop (Embed.inj TStar.mk) (hStateBasic.get_hla mNew ++ hStateBasic.get_hlt mNew) |>.toExpr
    let rightExpr ←
      if ¬hStateBasic.get_hrg mNew then
        hprop.hop (Embed.inj TStar.mk) (hStateBasic.get_hra mNew ++ hStateBasic.get_hrt mNew) |>.toExpr
      else
        hprop.hop (Embed.inj TStar.mk) ((hprop.hop (Embed.inj TTop.mk) []) :: hStateBasic.get_hra mNew ++ hStateBasic.get_hrt mNew) |>.toExpr
    let expr := mkApp2 (mkConst ``himpl) leftExpr rightExpr
    addToHyp expr




elab "hMain" : tactic => hMain (hstate' := hState_) (TStar ⊕ TWand ⊕ TPure ⊕ TEmp ⊕ TAtomic ⊕ TTop ⊕ TForall ⊕ TExists)

elab "rev_pure_hard" : tactic => do
  {| try subst_vars |}
  for n in <- revExt.getSSR do
    withMainContext do
    {| try revert $n:ident |}
  revExt.setSSR []


macro "hsimp'" : tactic => `(tactic|
((try simp [qwandE, qstarE]); hMain; sorry; intro E; rw[←E]; clear E; rev_pure_hard))



elab "reverse_goals" : tactic => do
  let gs <- getUnsolvedGoals
  setGoals gs.reverse

register_option hsimp.verify : Bool := {
  defValue := false,
  descr    := "hsimp"
}

register_option hsimp.yolo : Bool := {
  defValue := false,
  descr    := "hsimp"
}

macro "____new_xsimp" : tactic => `(tactic|
((try simp only [qwandE, qstarE]); hMain; sorry; intro E;rw[←E]; clear E; rev_pure_hard; (try apply True.intro); try hsimp))

macro "_xsimp_" : tactic =>`(tactic| (____new_xsimp; rotate_left))

elab "init_script" : tactic => do
    tacticScriptRef.set (∅)


elab "test_mode_init_current_position" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)


macro "__pr_xsimp" : tactic => `(tactic|
( try simp only [qwandE, qstarE]
  sep_norm
  apply init_proof_reconstruction
  apply_script
  try (simp only [sep, hstar_hempty_r, hstar_hempty_l, List.append, List.eraseIdx]; try apply final_left_right)
  try rev_pure
  try hsimp ))



elab "start_prove_with_nwo" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)
   let flag' ← getBoolOption `hsimp.yolo false
      if flag' then
        tacticScriptRef.modify (fun m => m.insert decl #[])
