import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `make_rev_list` (resources/make_rev_list/make_rev_list_new.ml):
    reverse a list (into a fresh list). The OCaml list is a heap list here
    (`MList`); the `List.fold_left` is a `while` loop over the list cells. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def make_rev_list :=
  fun l =>
    ref acc := ⟨val_loc null⟩ in
    ref cur := l in
    while (let c := !cur in c != ⟨val_loc null⟩) {
      let c := !cur in
      let x := !c in
      let cn := c ++ 1 in
      let nx := !cn in
      let a := !acc in
      let n := mk_node x a in
      acc := n;
      cur := nx
    };
    !acc

lemma make_rev_list_spec (L : List val) (l : val) :
    { MList L l }
    [ make_rev_list l ]
    { v, MList L.reverse v ∗ MList L l } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xref
  xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
  eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) => ∃ʰ (pre : List val) (c a : val),
      ⌜L = pre ++ rest ∧ b = !rest.isEmpty⌝ ∗ p ~~> a ∗ p_1 ~~> c ∗
      MLSeg pre l c ∗ MList rest c ∗ MList pre.reverse a)
    (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
  · exact InvImage.wf _ wellFounded_lt
  · xsimp [(!L.isEmpty), L, ([] : List val), l, val_loc null]
    all_goals try simp only [MLSeg, MList, List.reverse_nil]
    all_goals try xsimp
    all_goals try simp
  · intro b X
    xwp
    xpull; intro pre c a ⟨hL, hb⟩
    xchange (MList_null_iff X c); intro hnull
    xapp triple_get
    xstep triple_neq
    xsimp
    all_goals first | rfl | (cases X <;> simp_all [is_true])
  · intro X
    xwp
    xpull; intro pre c a ⟨hL, hb⟩
    obtain ⟨y, X', rfl⟩ := List.exists_cons_of_ne_nil hb
    simp only [MList]
    xpull; intro q r ⟨hc, hq⟩; subst hc
    xapp triple_get
    xstep triple_get
    xstep triple_ptr_add
    xstep triple_get
    xstep triple_get
    xstep mk_node_spec
    intro n hn
    xstep triple_set
    xapp triple_set
    obtain ⟨rfl, hn⟩ := hn
    rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
    xchange (MLSeg_snoc pre l q x x_1 hq)
    xchange (MList_cons_intro n x x_2 pre.reverse hn)
    rw [show x :: pre.reverse = (pre ++ [x]).reverse by simp]
    xsimp [(!X'.isEmpty), X', pre ++ [x], x_1, val_loc n]
    all_goals first | (show X'.length < (x :: X').length; simp) | simp
  · intro v; dsimp only
    xpull; intro rest pre c a ⟨hL, hb⟩
    obtain rfl : rest = [] := by cases rest <;> simp_all
    xapp triple_get
    xchange (MLSeg_MList pre [] l c)
    xsimp
    all_goals simp_all
  get_xsimp_time
  end_time!

end Lang
