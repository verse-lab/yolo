import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `array_of_rev_list` (resources/array_of_rev_list/array_of_rev_list_new.ml):
    an array holding the reversed list. The list length is computed by a
    traversal; `Array.make` is `alloc` + header; `List.iteri` is a `while` loop. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def array_of_rev_list :=
  fun l =>
    ref cnt := 0 in
    ref cur := l in
    while (let c := !cur in c != ⟨val_loc null⟩) {
      let c := !cur in
      let cn := c ++ 1 in
      let nx := !cn in
      let n0 := !cnt in
      let n1 := n0 + 1 in
      cnt := n1;
      cur := nx
    };
    let n := !cnt in
    let m := n + 1 in
    let a := alloc m in
    a := n;
    cur := l;
    ref i := 0 in
    while (let c := !cur in c != ⟨val_loc null⟩) {
      let c := !cur in
      let x := !c in
      let cn := c ++ 1 in
      let nx := !cn in
      let k := !i in
      let j := n - 1 in
      let idx := j - k in
      val_array_set a idx x;
      let k1 := k + 1 in
      i := k1;
      cur := nx
    };
    a

lemma array_of_rev_list_spec (L : List val) (l : val) :
    { MList L l }
    [ array_of_rev_list l ]
    { v, ∃ʰ a, ⌜v = val_loc a⌝ ∗ harray L.reverse a ∗ MList L l } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xref
  -- loop 1: length
  xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
  eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) => ∃ʰ (pre : List val) (c : val),
      ⌜L = pre ++ rest ∧ b = !rest.isEmpty⌝ ∗ p ~~> val_int pre.length ∗ p_1 ~~> c ∗
      MLSeg pre l c ∗ MList rest c)
    (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
  · exact InvImage.wf _ wellFounded_lt
  · xsimp [(!L.isEmpty), L, ([] : List val), l]
    all_goals try simp only [MLSeg, List.length_nil]
    all_goals try xsimp
    all_goals try simp
  · intro b X
    xwp
    xpull; intro pre c ⟨hL, hb⟩
    xchange (MList_null_iff X c); intro hnull
    xapp triple_get
    xstep triple_neq
    xsimp [pre, ?]
    all_goals first | rfl | (cases X <;> simp_all [is_true])
  · intro X
    xwp
    xpull; intro pre c ⟨hL, hb⟩
    obtain ⟨y, X', rfl⟩ := List.exists_cons_of_ne_nil hb
    simp only [MList]
    xpull; intro q r ⟨hc, hq⟩; subst hc
    xapp triple_get
    xstep triple_ptr_add
    xstep triple_get
    xstep triple_get
    xstep triple_add
    xstep triple_set
    xapp triple_set
    rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
    xchange (MLSeg_snoc pre l q _ _ hq)
    xsimp [(!X'.isEmpty), X', pre ++ [y], ?]
    all_goals first | (show X'.length < (y :: X').length; simp) | simp | omega
  · intro w; try dsimp only
    xpull; intro rest pre c ⟨hL, hb⟩
    obtain rfl : rest = [] := by cases rest; rfl; simp at hb
    simp only [List.append_nil] at hL; subst hL
    simp only [MList]; xpull
    apply wp_of_wpgen; rw [wpgen]
    xapp triple_get
    xstep triple_add
    have hal := triple_alloc_n ((L.length : ℤ) + 1) (by omega)
    xstep hal
    intro a ⟨ha, hanull⟩; subst ha
    rw [show ((L.length : ℤ) + 1).natAbs = L.length + 1 by omega]
    simp only [make_list, hrange_succ]
    xstep triple_set
    xstep triple_set
    rw [← wp_equiv, make_list_eq_replicate]
    xchange (harray_of_cells_replicate L.length val_uninit a)
    xchange (MLSeg_null L l)
    xref
    -- loop 2: fill the array from the end
    xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
    eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) => ∃ʰ (pre : List val) (c : val),
        ⌜L = pre ++ rest ∧ b = !rest.isEmpty⌝ ∗ p_2 ~~> val_int pre.length ∗ p_1 ~~> c ∗
        MLSeg pre l c ∗ MList rest c ∗
        harray (List.replicate (L.length - pre.length) val_uninit ++ pre.reverse) a)
      (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
    · exact InvImage.wf _ wellFounded_lt
    · xsimp [(!L.isEmpty), L, ([] : List val), l]
      all_goals try simp only [MLSeg, MList, List.length_nil, Nat.sub_zero, List.reverse_nil,
        List.append_nil]
      all_goals try xsimp
      all_goals try simp
    · intro b X
      xwp
      xpull; intro pre c ⟨hL, hb⟩
      xchange (MList_null_iff X c); intro hnull
      xapp triple_get
      xstep triple_neq
      xsimp [pre, ?]
      all_goals first | rfl | (cases X <;> simp_all [is_true])
    · intro X
      xwp
      xpull; intro pre c ⟨hL, hb⟩
      obtain ⟨y, X', rfl⟩ := List.exists_cons_of_ne_nil hb
      subst hL
      have hs := fun i v (h : 0 ≤ i ∧ i < _) => triple_array_set
        (List.replicate (X'.length + 1) val_uninit ++ pre.reverse) a i v h
      simp only [MList]
      xpull; intro q r ⟨hc, hq⟩; subst hc
      xapp triple_get
      xstep triple_get
      xstep triple_ptr_add
      xstep triple_get
      xstep triple_get
      xstep triple_sub
      xstep triple_sub
      xstep hs
      all_goals try (constructor <;> (simp <;> omega))
      xstep triple_add
      xstep triple_set
      xapp triple_set
      rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega,
        show ((pre.length : ℤ) + ((X'.length : ℤ) + 1) - 1 - pre.length).natAbs = (X'.length + 1) - 1 by omega,
        set_replicate_append _ _ _ _ (by omega)]
      xchange (MLSeg_snoc pre l q _ _ hq)
      xsimp [(!X'.isEmpty), X', pre ++ [x], ?]
      all_goals first | (show X'.length < (x :: X').length; simp) | simp |
        (rw [show pre.length + (X'.length + 1) - (pre.length + 1) = X'.length by omega]; exact himpl_refl _)
    · intro w2; try dsimp only
      xpull; intro rest pre c ⟨hL, hb⟩
      obtain rfl : rest = [] := by cases rest; rfl; simp at hb
      simp only [List.append_nil] at hL; subst hL
      simp only [MList]; xpull
      xchange (MLSeg_null L l)
      xval
      xsimp [a]
      all_goals simp
  get_xsimp_time
  end_time!

end Lang
