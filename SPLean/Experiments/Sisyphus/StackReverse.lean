import SPLean.Experiments.Sisyphus.StackFilter

/-! WIP (phase-1 body blocked on an xsimp/xpull quirk, see notes). Sisyphus benchmark `stack_reverse` (resources/stack_reverse/stack_reverse_new.ml):
    drain the stack into a FIFO queue, then push the queue's elements back onto
    the stack. The queue (front/back pointers, `QueueRep`) and the stack share the
    nodes, which are relinked rather than copied. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def stack_reverse :=
  fun s =>
    ref qf := ⟨val_loc null⟩ in
    ref qb := ⟨val_loc null⟩ in
    while (let c := !s in c != ⟨val_loc null⟩) {
      let c := !s in
      let cn := c ++ 1 in
      let nx := !cn in
      s := nx;
      cn := ⟨val_loc null⟩;
      let f := !qf in
      let e := f = ⟨val_loc null⟩ in
      if e then
        (qf := c;
        qb := c)
      else
        (let b := !qb in
        let bn := b ++ 1 in
        bn := c;
        qb := c)
    };
    let f := !qf in
    ref cur := f in
    while (let c := !cur in c != ⟨val_loc null⟩) {
      let c := !cur in
      let cn := c ++ 1 in
      let nx := !cn in
      let h := !s in
      cn := h;
      s := c;
      cur := nx
    }

lemma stack_reverse_spec (L : List val) (s : loc) (h0 : val) :
    { s ~~> h0 ∗ MList L h0 }  -- i.e. `Stack L s`
    [ stack_reverse s ]
    { _, Stack L.reverse s } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xref
  -- phase 1: drain the stack into the queue
  xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
  eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) =>
      ∃ʰ (dn : List val) (c fr bkp : val),
      ⌜dn ++ rest = L ∧ b = !rest.isEmpty⌝ ∗ s ~~> c ∗ MList rest c ∗
      p ~~> fr ∗ p_1 ~~> bkp ∗ QueueRep dn fr bkp)
    (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
  · exact InvImage.wf _ wellFounded_lt
  · xsimp [(!L.isEmpty), L, ([] : List val), h0, val_loc null, val_loc null]
    all_goals try simp only [QueueRep]
    all_goals try xsimp
    all_goals try simp
  · intro b X
    xwp
    xpull; intro dn c fr bkp ⟨hL, hb⟩
    xchange (MList_null_iff X c); intro hnull
    xapp triple_get
    xstep triple_neq
    xsimp [dn, ?, fr, bkp]
    all_goals first | rfl | (cases X <;> simp_all [is_true])
  · intro X
    rcases X with _ | ⟨y, X'⟩
    · xwp; xpull; intros; simp_all
    simp only [MList]
    xwp
    xpull; intro dn c fr bkp q r ⟨hc, hq⟩; subst hc
    xapp triple_get
    xstep triple_ptr_add
    xstep triple_get
    xstep triple_set
    xstep triple_set
    xstep triple_get
    xchange (QueueRep_nil_null dn fr bkp); intro hfnull
    xstep triple_eq
    rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
    xif
    { intro he
      have hd : dn = [] := by simpa [is_true, hfnull] using he
      subst hd
      simp only [QueueRep]; xpull
      xstep triple_set
      xapp triple_set
      xchange (QueueRep_enq_empty q y hq)
      xsimp [(!X'.isEmpty), X', [y], ?, val_loc q, val_loc q]
      all_goals first | (show X'.length < (y :: X').length; simp) | simp }
    { intro he
      have hd : dn ≠ [] := by simpa [is_true, hfnull] using he
      obtain ⟨z, D, rfl⟩ := List.exists_cons_of_ne_nil hd
      simp only [QueueRep]
      xpull; intro Q' x bl ⟨hQ, hbk, hbl⟩; subst hbk
      xstep triple_get
      xstep triple_ptr_add
      xstep triple_set
      xapp triple_set
      rw [show ((bl : ℤ) + 1).natAbs = bl + 1 by omega]
      xchange (QueueRep_enq Q' x fr bl q y hbl hq)
      xsimp [(!X'.isEmpty), X', z :: D ++ [y], ?, fr, val_loc q]
      all_goals first | (show X'.length < (y :: X').length; simp) | (rw [hQ]; simp) | simp_all }
  · sorry
  get_xsimp_time
  end_time!

end Lang
