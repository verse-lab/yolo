import SPLean.Extra.Yolo.Core

/-!
# Yolo: proof reconstruction

Heap predicates are normalised into the list form `sep [h₁, …, hₙ]`; every
simplification step recorded by the unverified phase corresponds to one of the
lemmas below, stated over lists so that items are addressed by index.
`apply_script` replays the recorded script of the current declaration.
-/

open Lean Lean.Expr Lean.Meta Qq
open Lean Elab Command Term Meta Tactic

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false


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
