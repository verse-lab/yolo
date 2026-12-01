import SPLean.Extra.Yolo.Reconstruction

/-!
# Yolo: simplification behaviour of the standard operators

One `Eval` instance per operator tag. Every state change is paired with the
reconstruction step (see `Reconstruction.lean`) that justifies it.
-/

open Lean Lean.Expr Lean.Meta Qq
open Lean Elab Command Term Meta Tactic

set_option linter.unusedVariables false

section helpers
variable [hStateBasic α hstate']

/-- `h` cannot be simplified on the right: move it to `Hra`. -/
def keepRight (h : hprop α) : YoloM α hstate' Unit := do
  hra.set (h :: (← getHra))
  popHrt
  tacticScript.push (← `(tacticSeq| apply keep_right))

/-- `h` is an ordinary item on the left: move it to `Hla`. -/
def accOtherLeft (h : hprop α) : YoloM α hstate' Unit := do
  hla.set (h :: (← getHla))
  popHlt
  tacticScript.push (← `(tacticSeq| apply acc_other_left))

/-- Default `evaluateLR`: nothing to do but try to close the goal by reflexivity. -/
def finalLR : YoloM α hstate' Bool := do
  tacticScript.push (← `(tacticSeq| try apply final_left_right))
  return true

end helpers

section
variable [hStateBasic γ hstate'] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]

/-- Default `evaluateWand`: cancel the premise `h₁` against an item of `Hla`,
    otherwise keep the wand. -/
def evaluateWandDefault [Embed TWand γ] [Embed TStar γ] (h₁ h₂ : hprop γ) :
    YoloM γ hstate' Unit := do
  let hla₀ ← getHla
  let hs := (← getHlw).tail
  let some (newHla, j) ← findIdx hla₀ h₁ | do
    hla.set (hprop.mk TWand.mk [h₁, h₂] :: hla₀)
    hlw.set hs
    tacticScript.push (← `(tacticSeq| apply keep_wand_left))
  hla.set []
  hlw.set hs
  hlt.set (newHla ++ h₂.toList ++ (← getHlt))
  tacticScript.push (← `(tacticSeq| apply hwand_process_cancel_left 0 $(numLit j); my_simp; apply hwand_move_empty_left))

instance [Embed TStar γ] : Eval TEmp γ (hstate' := hstate') where
  evaluate _ _ := do
    popHlt
    tacticScript.push (← `(tacticSeq| apply emp_left))
  evaluateWand _ _ h₂ := do
    -- `emp -∗ h₂` ≡ `h₂`: drop the wand (the original left it in `Hlw`, looping)
    hlw.set (← getHlw).tail
    hlt.set (h₂.toList ++ (← getHlt))
    tacticScript.push (← `(tacticSeq| apply hwand_emp_left))
  evaluateR _ _ := do
    popHrt
    tacticScript.push (← `(tacticSeq| apply emp_right))
  evaluateLR _ _ := finalLR

instance [Embed TStar γ] [Embed TWand γ] : Eval TPure γ (hstate' := hstate') where
  evaluate x _ := do
    customHave x.e
    popHlt
    tacticScript.push (← `(tacticSeq| apply_pure_left))
  evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
  evaluateR x _ := do
    myAddGoal x.e
    popHrt
    tacticScript.push (← `(tacticSeq| apply pure_right))
  evaluateLR _ _ := finalLR

instance [Embed TEmp γ] [Embed TWand γ] [Embed TStar γ] : Eval TStar γ (hstate' := hstate') where
  evaluate _ _ := return ( )
  evaluateWand _ h₁ h₂ := do
    let hs := (← getHlw).tail
    let empH : hprop γ := hprop.mk TEmp.mk
    let mut rest : Array (hprop γ) := #[]   -- premises that could not be cancelled
    let mut hlaCur ← getHla
    let mut cur : Nat := 0                   -- index of the current premise in the wand
    for el in h₁.toList do
      if ← el.isDefEq empH then
        tacticScript.push (← `(tacticSeq| apply hwand_process_emp_left $(numLit cur); my_simp))
        continue
      let some (hlaNew, j) ← findIdx hlaCur el | do rest := rest.push el; cur := cur + 1
      hlaCur := hlaNew
      tacticScript.push (← `(tacticSeq| apply hwand_process_cancel_left $(numLit cur) $(numLit j); my_simp))
    hlw.set hs
    match rest.toList with
    | [] =>
      hla.set []
      hlt.set (hlaCur ++ h₂.toList ++ (← getHlt))
      tacticScript.push (← `(tacticSeq| apply hwand_move_empty_left))
    | [x] =>
      hla.set (hprop.mk TWand.mk [x, h₂] :: hlaCur)
      tacticScript.push (← `(tacticSeq| apply keep_wand_left))
    | l =>
      hla.set (hprop.mk TWand.mk [hprop.mk TStar.mk l, h₂] :: hlaCur)
      tacticScript.push (← `(tacticSeq| apply keep_wand_left))
  evaluateR _ _ := return ( )
  evaluateLR _ _ := return true

/-! ### Atomic predicates; extensible through expression handlers -/

/-- A handler for atomic predicates of a particular shape (e.g. points-to);
    returns `none` if it does not apply. -/
def ExprHandler (α : Type) (hstate' : Type → Type) :=
  Expr → hprop α → StateRefT (hstate' α) TacticM (Option Unit)

class HasExprHandlers (γ : Type) (hstate' : Type → Type) where
  handlersLeft : List (ExprHandler γ hstate')
  handlersRight : List (ExprHandler γ hstate')

/-- `p ~~> v` on the right: cancel against `p ~~> v'` on the left, generating `v = v'`. -/
def hsingleHandler [Embed TAtomic γ] : ExprHandler γ hstate' := fun e h => do
  match_expr e with
  | hsingle p v =>
    if p.isMVar then keepRight h
    else
      try
        let ((newHla, v'), i) ← findPointerIdx (← getHla) p
        hla.set newHla
        popHrt
        tacticScript.push (← `(tacticSeq| apply cancel_same_hsingle_right $(numLit i) _ (by rfl) <;> xsimp_hsingle_discharge))
        myAddGoalLeft (← mkEq v v')
        {| first
           | focus
               xsimp_hsingle_discharge
               done
           | xsimp_hsingle_discharge; rotate_left |}
      catch _ => keepRight h
    return some ( )
  | _ => return none

/-- `protect Q` is never simplified. -/
def protectHandler : ExprHandler γ hstate' := fun e h => do
  match_expr e with
  | protect _ => keepRight h; return some ( )
  | _ => return none

instance [Embed TAtomic γ] : HasExprHandlers γ hstate' where
  handlersLeft := []
  handlersRight := [hsingleHandler, protectHandler]

def runHandlers (hs : List (ExprHandler γ hstate')) (e : Expr) (h : hprop γ) :
    YoloM γ hstate' Bool := do
  for handler in hs do
    if (← handler e h).isSome then return true
  return false

instance [ToExprT γ] [Embed TAtomic γ] [Embed TStar γ] [Embed TWand γ] [HasExprHandlers γ hstate'] :
    Eval TAtomic γ (hstate' := hstate') where
  evaluate x h := do
    unless ← runHandlers (HasExprHandlers.handlersLeft (γ := γ)) x.e h do
      accOtherLeft h
  evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
  evaluateR x h := do
    if x.e.isMVar then keepRight h
    else unless ← runHandlers (HasExprHandlers.handlersRight (γ := γ)) x.e h do
      let some (hlaNew, i) ← findIdx (← getHla) h | keepRight h
      hla.set hlaNew
      popHrt
      tacticScript.push (← `(tacticSeq| apply process_cancel_right_ $(numLit i) ; my_simp))
  evaluateLR x _ := do
    if x.e.isMVar then
      -- a frame metavariable on the right: instantiate it with the whole left side
      x.e.mvarId!.assign (← (hprop.mk TStar.mk (← getHla) : hprop γ).toExpr)
      hla.set []
      hra.set []
      hrg.set false
      tacticScript.push (← `(tacticSeq| apply_refl_left_right))
    return true

instance [Embed TTop γ] [Embed TStar γ] [Embed TWand γ] : Eval TTop γ (hstate' := hstate') where
  evaluate _ h := accOtherLeft h
  evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
  evaluateR _ _ := do
    if ← getHrg then
      popHrt
      tacticScript.push (← `(tacticSeq| apply set_hrg_keep_top_right))
    else
      hrg.set true
      popHrt
      tacticScript.push (← `(tacticSeq| apply set_hrg_right))
      -- `⊤` on the right absorbs; cancel pairs of `⊤` on both sides
      let top : hprop γ := hprop.mk TTop.mk
      let mut hrtCur ← getHrt
      let mut hlaCur ← getHla
      repeat
        let some (hrtNew, i) ← findIdx hrtCur top | break
        let some (hlaNew, j) ← findIdx hlaCur top | break
        hrtCur := hrtNew
        hlaCur := hlaNew
        tacticScript.push (← `(tacticSeq| apply process_cancel_right $(numLit i) $(numLit j) ; my_simp))
      hla.set hlaCur
      hrt.set hrtCur
  evaluateLR _ _ := finalLR

def hprop.isPureFalse? [Embed TPure γ] : hprop γ → Bool
  | .hop op _ => match (matchExpr op : Option TPure) with
    | some (TPure.mk e) => e.isConstOf ``False
    | none => false

instance [Embed TPure γ] [Embed TStar γ] [Embed TWand γ] : Eval TWand γ (hstate' := hstate') where
  evaluate _ h := do
    hlw.set (h :: (← getHlw))
    popHlt
    tacticScript.push (← `(tacticSeq| apply acc_wand_left))
  evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
  evaluateR _ h := do
    if ← (h.arg! 0).isDefEq (h.arg! 1) then
      popHrt
      tacticScript.push (← `(tacticSeq| apply hwand_same_right))
    else keepRight h
  evaluateLR _ h := do
    let (h₁, h₂) := (h.arg! 0, h.arg! 1)
    if h₁.isPureFalse? then
      hla.set []
      hra.set []
      tacticScript.push (← `(tacticSeq| apply hwand_hfalse_left_right))
      return true
    else
      -- `Hla ==> h₁ -∗ h₂` becomes `h₁ ∗ Hla ==> h₂`
      hlt.set (h₁.toList ++ (← getHla))
      hla.set []
      hrt.set h₂.toList
      hra.set []
      tacticScript.push (← `(tacticSeq| apply hwand_left_right))
      return false

instance [Embed TStar γ] [Embed TWand γ] : Eval TExists γ (hstate' := hstate') where
  evaluate x h := do
    let hltOld ← getHlt
    let name ← Lean.Meta.getUnusedUserName x.n
    let freshVar ← helper x.t name
    let h' ← (h.arg! 0).instantiate freshVar
    hlt.set (h'.toList ++ hltOld.tail)
    tacticScript.push (← `(tacticSeq| apply_exists_left $(Lean.mkIdent name)))
  evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
  evaluateR x h := do
    let hs := (← getHrt).tail
    let body := h.arg! 0
    -- instantiate with a fresh metavariable, unless a hint is provided
    let withMVar : YoloM γ hstate' Unit := do
      let p ← (← getMainGoal).withContext do mkFreshExprMVar x.t
      hrt.set ((← body.instantiate p).toList ++ hs)
      tacticScript.push (← `(tacticSeq| apply_exists_right $(Lean.mkIdent x.n)))
    match ← hintExt.getSSR with
    | [] => withMVar
    | hint :: hints' =>
      hintExt.setSSR hints'
      match hint with
      | `(hint| ?) => withMVar
      | `(hint| $t:term) =>
        let tExpr ← Elab.Term.elabTerm t none
        hrt.set ((← body.instantiate tExpr).toList ++ hs)
        tacticScript.push (← `(tacticSeq| apply hexists_right _ $t))
      | _ => throwError "xsimp_r_hexists_apply_hints: @ unreachable"
  evaluateLR _ _ := finalLR

instance [Embed TStar γ] [Embed TWand γ] : Eval TForall γ (hstate' := hstate') where
  evaluate _ h := accOtherLeft h
  evaluateWand _ h₁ h₂ := evaluateWandDefault h₁ h₂
  evaluateR _ h := do
    let some (hlaNew, i) ← findIdx (← getHla) h | keepRight h
    hla.set hlaNew
    popHrt
    tacticScript.push (← `(tacticSeq| apply process_cancel_right 0 $(numLit i) ; my_simp))
  evaluateLR x h := do
    let name ← Lean.Meta.getUnusedUserName x.n
    let freshVar ← helper x.t name (isForall := true)
    let h' ← (h.arg! 0).instantiate freshVar
    hra.set []
    hrt.set h'.toList
    tacticScript.push (← `(tacticSeq| apply_hforall_left_right $(Lean.mkIdent name)))
    return false

end
