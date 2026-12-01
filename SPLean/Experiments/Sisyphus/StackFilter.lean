import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `stack_filter` (resources/stack_filter/stack_filter_new.ml):
    drain the stack, keeping the elements satisfying `f` on an auxiliary stack,
    then drain the auxiliary stack back (restoring the order). A stack is a cell
    pointing to a linked list (`Stack`); kept nodes are relinked, dropped nodes
    are freed. -/

open Theories prim val trm

/-- A stack: a cell holding a pointer to the list of its elements (top first). -/
def Stack (L : List val) (s : loc) : hProp := ∃ʰ h, s ~~> h ∗ MList L h

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def stack_filter :=
  fun f s =>
    ref keep := ⟨val_loc null⟩ in
    while (let c := !s in c != ⟨val_loc null⟩) {
      let c := !s in
      let cn := c ++ 1 in
      let nx := !cn in
      s := nx;
      let x := !c in
      let b := f x in
      if b then
        (let k := !keep in
        cn := k;
        keep := c)
      else
        (free c;
        free cn)
    };
    while (let c := !keep in c != ⟨val_loc null⟩) {
      let c := !keep in
      let cn := c ++ 1 in
      let nx := !cn in
      keep := nx;
      let h := !s in
      cn := h;
      s := c
    }

lemma stack_filter_spec (f : val) (fp : val → Bool) (L : List val) (s : loc) (h0 : val)
    (Hf : ∀ x, { ⌜True⌝ } [f x] { b, ⌜b = fp x⌝ }) :
    { s ~~> h0 ∗ MList L h0 }  -- i.e. `Stack L s`
    [ stack_filter f s ]
    { _, Stack (L.filter fp) s } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  -- phase 1: drain `s`, keeping the selected nodes on `keep` (reversed)
  xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
  eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) =>
      ∃ʰ (done : List val) (c k : val),
      ⌜done ++ rest = L ∧ b = !rest.isEmpty⌝ ∗ s ~~> c ∗ p ~~> k ∗
      MList rest c ∗ MList (done.filter fp).reverse k)
    (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
  · exact InvImage.wf _ wellFounded_lt
  · xsimp [(!L.isEmpty), L, ([] : List val), ?, val_loc null]
    all_goals try simp only [MList, List.filter_nil, List.reverse_nil]
    all_goals try xsimp
    all_goals try simp
  · intro b X
    xwp
    xpull; intro done c k ⟨hL, hb⟩
    xchange (MList_null_iff X c); intro hnull
    xapp triple_get
    xstep triple_neq
    xsimp [done, ?, k]
    all_goals first | rfl | (cases X <;> simp_all [is_true])
  · intro X
    xwp
    xpull; intro done c k ⟨hL, hb⟩
    obtain ⟨y, X', rfl⟩ := List.exists_cons_of_ne_nil hb
    simp only [MList]
    xpull; intro q r ⟨hc, hq⟩; subst hc
    xapp triple_get
    xstep triple_ptr_add
    xstep triple_get
    xstep triple_set
    xstep triple_get
    xstep Hf
    rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
    xif
    { intro hy
      xstep triple_get
      xstep triple_set
      xapp triple_set
      xchange (MList_cons_intro q x_1 _ _ hq)
      xsimp [(!X'.isEmpty), X', done ++ [x_1], x, val_loc q]
      all_goals first | (show X'.length < (x_1 :: X').length; simp) | simp | (simp [hy]; try xsimp) }
    { intro hy
      xstep triple_free
      xapp triple_free
      xsimp [(!X'.isEmpty), X', done ++ [x_1], x, k]
      all_goals first | (show X'.length < (x_1 :: X').length; simp) | simp | (simp [hy]; try xsimp) }
  · intro w; try dsimp only
    xpull; intro rest done c k ⟨hL, hb⟩
    obtain rfl : rest = [] := by cases rest; rfl; simp at hb
    simp at hL; subst hL
    simp only [MList]; xpull
    -- phase 2: drain `keep` back onto `s`
    xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
    eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (R : List val) =>
        ∃ʰ (S : List val) (k c : val),
        ⌜R.reverse ++ S = done.filter fp ∧ b = !R.isEmpty⌝ ∗ p ~~> k ∗ s ~~> c ∗
        MList R k ∗ MList S c)
      (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
    · exact InvImage.wf _ wellFounded_lt
    · xsimp [(!(done.filter fp).reverse.isEmpty), (done.filter fp).reverse, ([] : List val), ?, val_loc null]
      all_goals try simp only [MList]
      all_goals try xsimp
      all_goals try simp
    · intro b R
      xwp
      xpull; intro S k c ⟨hL, hb⟩
      xchange (MList_null_iff R k); intro hnull
      xapp triple_get
      xstep triple_neq
      xsimp [S, ?, c]
      all_goals first | rfl | (cases R <;> simp_all [is_true])
    · intro R
      xwp
      xpull; intro S k c ⟨hL, hb⟩
      obtain ⟨y, R', rfl⟩ := List.exists_cons_of_ne_nil hb
      simp only [MList]
      xpull; intro q r ⟨hc, hq⟩; subst hc
      xapp triple_get
      xstep triple_ptr_add
      xstep triple_get
      xstep triple_set
      xstep triple_get
      xstep triple_set
      xapp triple_set
      rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
      xchange (MList_cons_intro q y _ _ hq)
      xsimp [(!R'.isEmpty), R', y :: S, ?, val_loc q]
      all_goals first | (show R'.length < (y :: R').length; simp) | simp_all
    · intro w2; try dsimp only
      xpull; intro R S k c ⟨hL, hb⟩
      obtain rfl : R = [] := by cases R; rfl; simp at hb
      simp at hL; subst hL
      simp only [MList, Stack]
      xsimp
  get_xsimp_time
  end_time!

end Lang
