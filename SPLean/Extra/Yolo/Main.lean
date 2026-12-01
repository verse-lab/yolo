import SPLean.Extra.Yolo.Operators
import SPLean.Extra.Yolo.SymReplay

/-!
# Yolo: main loop and user-facing tactics

`hMain γ` runs the unverified simplifier for the operator sum `γ`:
it reads the goal `Q ==> R`, simplifies the six-component state until a fixpoint,
records the reconstruction script for the current declaration in
`tacticScriptRef`, and replaces the goal by the simplified entailment
(justified by an equation left as a separate goal, closed by `sorry` in
unverified mode).
-/

open Lean Lean.Expr Lean.Meta Qq
open Lean Elab Command Term Meta Tactic

section
variable [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [hStateBasic α hstate']
  [Eval α α (hstate' := hstate')] [Embed TWand α]

/-- Left-hand side: process `Hlt`, then the wands accumulated in `Hlw`. -/
partial def hStateL : YoloM α hstate' Unit := do
  match ← getHlt with
  | h@(.hop op _) :: _ => Eval.evaluate op h
  | [] =>
    match ← getHlw with
    | .hop op args :: _ =>
      unless (matchExpr op : Option TWand).isSome do throwError "1xsimp_step_l: @ unreachable"
      let h₁ := args[0]!
      let .hop op₁ _ := h₁
      Eval.evaluateWand op₁ h₁ args[1]!
    | [] => return
  hStateL

/-- Right-hand side: process `Hrt` (requires the left to be fully processed). -/
partial def hStateR : YoloM α hstate' Unit := do
  match ← getHlw, ← getHlt, ← getHrt with
  | [], [], h@(.hop op _) :: _ => Eval.evaluateR op h
  | [], [], [] => return
  | _, _, _ => throwError "r2:not implemented"
  hStateR

/-- Both sides: final steps; returns `true` when simplification is finished. -/
def hStateLR : YoloM α hstate' Bool := do
  if ← getHrg then
    if (← getHra).isEmpty then
      hla.set []
      hrg.set false
      tacticScript.push (← `(tacticSeq| apply htop_left_right))
    return true
  match ← getHra with
  | [h@(.hop op _)] => Eval.evaluateLR op h
  | _ => finalLR

def hStateSteps : YoloM α hstate' Unit := do
  repeat
    hStateL
    hStateR
    if ← hStateLR then break
end

/-- Replace the main goal `g` by `expr`, leaving `expr = g` as the first goal. -/
def addToHyp (expr : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let hypType ← mkEq expr (← goal.getType)
  let pfGoal ← mkFreshExprMVar hypType
  let mvarId ← goal.assert (← mkFreshUserName `h) hypType pfGoal
  replaceMainGoal [pfGoal.mvarId!, mvarId]

partial def hMain (γ : Type) [TIsDefEq γ γ] [TInstantiate γ γ] [ToExprT γ] [Inhabited γ]
    [hStateBasic γ hstate'] [Eval γ γ (hstate' := hstate')] [Embed TForall γ] [Embed TExists γ]
    [Embed TTop γ] [Embed TAtomic γ] [Embed TPure γ] [Embed TEmp γ] [Embed TWand γ]
    [Embed TStar γ] [HasToHprop γ γ] : TacticM Unit := do
  let mode := EqMode.ofNat (hsimp.eqMode.get (← getOptions))
  withMainContext <| withYoloSym mode do
  let st₀ : hstate' γ ← getEntailment
  let (( ), st) ← hStateSteps.run st₀
  let some decl ← getDeclName? | throwError "error with lemma name"
  let script := hStateBasic.get_tacticScript st
  tacticScriptRef.modify fun m => m.insert decl ((m.getD decl #[]).push script)
  currentPositionInTacticScriptRef.modify fun m => m.insert decl 0
  let g := (hStateBasic.get_hla (α := γ) (st := hstate') ·)
  match g st, hStateBasic.get_hlw st, hStateBasic.get_hlt st, hStateBasic.get_hra st,
      hStateBasic.get_hrg st, hStateBasic.get_hrt st with
  | [], [], [], [], false, [] => addToHyp (mkConst ``True)
  | hla, _, hlt, hra, hrg, hrt =>
    let star (l : List (hprop γ)) : MetaM Expr := (hprop.mk TStar.mk l : hprop γ).toExpr
    let lhs ← star (hla ++ hlt)
    let rhs ← star (if hrg then hprop.mk TTop.mk :: hra ++ hrt else hra ++ hrt)
    addToHyp (mkApp2 (mkConst ``himpl) lhs rhs)

elab "hMain" : tactic =>
  hMain (hstate' := hState_) (TStar ⊕ TWand ⊕ TPure ⊕ TEmp ⊕ TAtomic ⊕ TTop ⊕ TForall ⊕ TExists)

/-- Revert the pure facts introduced by the unverified simplifier. -/
elab "rev_pure_hard" : tactic => do
  {| try subst_vars |}
  for n in ← revExt.getSSR do
    withMainContext do {| try revert $n:ident |}
  revExt.setSSR []

register_option hsimp.verify : Bool := {
  defValue := false,
  descr    := "use the original (foundational, Ltac-style) xsimp"
}

register_option hsimp.yolo : Bool := {
  defValue := false,
  descr    := "use the fast unverified Yolo simplifier; when false (and verify false), \
               reconstruct proofs from the recorded scripts"
}

elab "test_mode_init_current_position" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)

/-- To be called at the start of a proof that uses Yolo: in unverified mode,
    clears the scripts recorded for this declaration; always rewinds replay. -/
elab "start_prove_with_nwo" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)
  if ← getBoolOption `hsimp.yolo false then
    tacticScriptRef.modify (fun m => m.insert decl #[])
