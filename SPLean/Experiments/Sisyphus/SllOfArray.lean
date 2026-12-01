import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `sll_of_array` (resources/sll_of_array/sll_of_array_new.ml):
    push every array element onto a list, then reverse the list in place. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def sll_of_array :=
  fun a N =>
    ref s := ⟨val_loc null⟩ in
    for i in [0:N] {
      let x := a[i] in
      let h := !s in
      let n := mk_node x h in
      s := n
    };
    ref prev := ⟨val_loc null⟩ in
    while (let c := !s in c != ⟨val_loc null⟩) {
      let c := !s in
      let cn := c ++ 1 in
      let nx := !cn in
      let pv := !prev in
      cn := pv;
      prev := c;
      s := nx
    };
    !prev

lemma sll_of_array_spec (a : loc) (l : List val) (N : ℤ) (hN : N = l.length) :
    { harray l a }
    [ sll_of_array a N ]
    { v, MList l v ∗ harray l a } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xfor (fun i => harray l a ∗ ∃ʰ h, p ~~> h ∗ MList (l.take i.toNat).reverse h)
  -- the initialisation goal is closed automatically in some modes
  all_goals try (simp only [MList]; xsimp; done)
  { intro i h1 h2
    xwp; xpull; intro h
    xapp triple_array_get
    xstep triple_get
    xstep mk_node_spec
    intro n hn
    xapp triple_set
    obtain ⟨rfl, hn⟩ := hn
    xchange (MList_cons_intro n _ x _ hn)
    rw [List.take_succ_toNat l i h1 h2, List.getD_natAbs_eq l i h1 h2]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    xsimp }
  { intro v; try dsimp only
    xpull; intro h
    xref
    xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
    eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) => ∃ʰ (acc : List val) (c pv : val),
        ⌜rest.reverse ++ acc = l ∧ b = !rest.isEmpty⌝ ∗ p ~~> c ∗ p_1 ~~> pv ∗
        MList rest c ∗ MList acc pv)
      (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
    · exact InvImage.wf _ wellFounded_lt
    · xsimp [(!l.reverse.isEmpty), l.reverse, ([] : List val), h, val_loc null]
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
    · intro w; try dsimp only
      xpull; intro rest acc c pv ⟨hL, hb⟩
      obtain rfl : rest = [] := by cases rest <;> simp_all
      xapp triple_get
      simp only [MList]
      xsimp
      all_goals first | xsimp | simp_all }
  get_xsimp_time
  end_time!

end Lang
