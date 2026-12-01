import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `sll_partition` (resources/sll_partition/sll_partition_new.ml):
    reverse the list in place, then drain it, pushing every element onto the
    "yes" or the "no" list. Nodes are relinked instead of copied (SPLean has no
    garbage collector to reclaim drained nodes); the second component of the
    result pair is returned through the out-parameter `out`. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def sll_partition :=
  fun f s out =>
    ref cur := s in
    ref prev := ⟨val_loc null⟩ in
    while (let c := !cur in c != ⟨val_loc null⟩) {
      let c := !cur in
      let cn := c ++ 1 in
      let nx := !cn in
      let pv := !prev in
      cn := pv;
      prev := c;
      cur := nx
    };
    let r := !prev in
    cur := r;
    ref yes := ⟨val_loc null⟩ in
    ref no := ⟨val_loc null⟩ in
    while (let c := !cur in c != ⟨val_loc null⟩) {
      let c := !cur in
      let cn := c ++ 1 in
      let nx := !cn in
      let x := !c in
      let b := f x in
      (if b then
        (let y := !yes in
        cn := y;
        yes := c)
      else
        (let n := !no in
        cn := n;
        no := c));
      cur := nx
    };
    let n := !no in
    out := n;
    !yes

lemma sll_partition_spec (f : val) (fp : val → Bool) (L : List val) (s : val) (out : loc) (w : val)
    (Hf : ∀ x, { ⌜True⌝ } [f x] { b, ⌜b = fp x⌝ }) :
    { MList L s ∗ out ~~> w }
    [ sll_partition f s out ]
    { v, MList (L.filter fp) v ∗ ∃ʰ n, out ~~> n ∗ MList (L.filter (fun x => !fp x)) n } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xref
  -- phase 1: in-place reversal (as in `sll_of_array`)
  xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
  eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) => ∃ʰ (acc : List val) (c pv : val),
      ⌜rest.reverse ++ acc = L.reverse ∧ b = !rest.isEmpty⌝ ∗ p ~~> c ∗ p_1 ~~> pv ∗
      MList rest c ∗ MList acc pv)
    (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
  · exact InvImage.wf _ wellFounded_lt
  · xsimp [(!L.isEmpty), L, ([] : List val), s, val_loc null]
    all_goals try simp only [MList]
    all_goals try xsimp
    all_goals try simp
  · intro b X
    xwp
    xpull; intro acc c pv ⟨hL, hb⟩
    xchange (MList_null_iff X c); intro hnull
    xapp triple_get
    xstep triple_neq
    xsimp
    all_goals first | rfl | (cases X <;> simp_all [is_true])
  · intro X
    xwp
    xpull; intro acc c pv ⟨hL, hb⟩
    obtain ⟨y, X', rfl⟩ := List.exists_cons_of_ne_nil hb
    simp only [MList]
    xpull; intro q r ⟨hc, hq⟩; subst hc
    xapp triple_get
    xstep triple_ptr_add
    xstep triple_get
    xstep triple_get
    xstep triple_set
    xstep triple_set
    xapp triple_set
    rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
    xchange (MList_cons_intro q y x_1 acc hq)
    xsimp [(!X'.isEmpty), X', y :: acc, x, val_loc q]
    all_goals first | (show X'.length < (y :: X').length; simp) | simp_all
  · intro w'; try dsimp only
    xpull; intro rest acc c pv ⟨hL, hb⟩
    obtain rfl : rest = [] := by cases rest <;> simp_all
    simp at hL; subst hL
    simp only [MList]; xpull
    apply wp_of_wpgen; rw [wpgen]
    xapp triple_get
    xstep triple_set
    xref
    xref
    xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
    eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) =>
        ∃ʰ (done : List val) (c yv nv : val),
        ⌜done ++ rest = L.reverse ∧ b = !rest.isEmpty⌝ ∗ p ~~> c ∗ p_2 ~~> yv ∗ p_3 ~~> nv ∗
        MList rest c ∗ MList (done.filter fp).reverse yv ∗
        MList (done.filter (fun x => !fp x)).reverse nv)
      (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
    · exact InvImage.wf _ wellFounded_lt
    · xsimp [(!L.reverse.isEmpty), L.reverse, ([] : List val), ?, val_loc null, val_loc null]
      all_goals try simp only [MList, List.filter_nil, List.reverse_nil]
      all_goals try xsimp
      all_goals try simp
    · intro b X
      xwp
      xpull; intro done c yv nv ⟨hL, hb⟩
      xchange (MList_null_iff X c); intro hnull
      xapp triple_get
      xstep triple_neq
      xsimp [done, ?, yv, nv]
      all_goals first | rfl | (cases X <;> simp_all [is_true])
    · intro X
      xwp
      xpull; intro done c yv nv ⟨hL, hb⟩
      obtain ⟨y, X', rfl⟩ := List.exists_cons_of_ne_nil hb
      simp only [MList]
      xpull; intro q r ⟨hc, hq⟩; subst hc
      xapp triple_get
      xstep triple_ptr_add
      xstep triple_get
      xstep triple_get
      xstep Hf
      rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
      xwp; xseq
      xif
      { intro hy
        xstep triple_get
        xstep triple_set
        xstep triple_set
        xapp triple_set
        xchange (MList_cons_intro q x_2 x_3 _ hq)
        xsimp [(!X'.isEmpty), X', done ++ [x_2], x_1, val_loc q, nv]
        all_goals first | (show X'.length < (x_2 :: X').length; simp) | (simp only [List.append_assoc, List.singleton_append]; simp_all) | (simp [hy]; try xsimp) }
      { intro hy
        xstep triple_get
        xstep triple_set
        xstep triple_set
        xapp triple_set
        xchange (MList_cons_intro q x_2 x_3 _ hq)
        xsimp [(!X'.isEmpty), X', done ++ [x_2], x_1, yv, val_loc q]
        all_goals first | (show X'.length < (x_2 :: X').length; simp) | (simp only [List.append_assoc, List.singleton_append]; simp_all) | (simp [hy]; try xsimp) }
    · intro w2; try dsimp only
      xpull; intro rest done c yv nv ⟨hL, hb⟩
      obtain rfl : rest = [] := by cases rest; rfl; simp at hb
      simp at hL; subst hL
      simp only [List.filter_reverse, List.reverse_reverse]
      apply wp_of_wpgen; rw [wpgen]
      xapp triple_get
      xstep triple_set
      xstep triple_get
      simp only [MList]
      xsimp
  get_xsimp_time
  end_time!

end Lang
