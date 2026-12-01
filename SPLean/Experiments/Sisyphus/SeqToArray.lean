import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `seq_to_array` (resources/seq_to_array/seq_to_array_new.ml):
    an array holding the elements of a sequence.

    Deviations from the OCaml original (first-order rendering):
    * the lazy functional sequence (`Sseq.t`, specified by `LSeq l s`) is a read-only
      heap list `MList L s`, and `Sseq.fold` is a `while` loop over its cells;
    * the fold's tuple accumulator `(len, ls)` becomes a counter ref plus a freshly
      allocated (reversed) heap list `ls` built with `mk_node`; since there is no GC,
      this intermediate list is left over in the postcondition (`MList L.reverse r`);
    * `match ls with [] -> [| |] | init :: rest -> ...` tests `ls` against `null`;
      the empty array is `alloc 1` with header `0`;
    * `Array.make len init` is `alloc` + header + a `for` loop storing `init`;
    * `List.fold_left` over `rest` is a `while` loop with the index in a ref. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true
set_option maxHeartbeats 0

lang_def seq_to_array :=
  fun s =>
    ref cnt := 0 in
    ref acc := ⟨val_loc null⟩ in
    ref cur := s in
    while (let c := !cur in c != ⟨val_loc null⟩) {
      let c := !cur in
      let x := !c in
      let cn := c ++ 1 in
      let nx := !cn in
      let n0 := !cnt in
      let n1 := n0 + 1 in
      cnt := n1;
      let a := !acc in
      let nd := mk_node x a in
      acc := nd;
      cur := nx
    };
    let n := !cnt in
    let ls := !acc in
    let e := ls = ⟨val_loc null⟩ in
    if e then
      (let a := alloc 1 in
      a := 0;
      a)
    else
      (let init := !ls in
      let lsn := ls ++ 1 in
      let rest := !lsn in
      let m := n + 1 in
      let a := alloc m in
      a := n;
      for k in [0:n] {
        val_array_set a k init
      };
      let idx := n - 2 in
      ref i := idx in
      cur := rest;
      while (let c := !cur in c != ⟨val_loc null⟩) {
        let c := !cur in
        let el := !c in
        let cn := c ++ 1 in
        let nx := !cn in
        let k := !i in
        val_array_set a k el;
        let k1 := k - 1 in
        i := k1;
        cur := nx
      };
      a)

lemma seq_to_array_spec (L : List val) (s : val) :
    { MList L s }
    [ seq_to_array s ]
    { v, ∃ʰ (a : loc) (r : val), ⌜v = val_loc a⌝ ∗ harray L a ∗ MList L s ∗ MList L.reverse r } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xref
  xref
  -- loop 1 (`Sseq.fold`): count the elements and collect them in reverse
  xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
  eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (rest : List val) => ∃ʰ (pre : List val) (c a : val),
      ⌜L = pre ++ rest ∧ b = !rest.isEmpty⌝ ∗ p ~~> val_int pre.length ∗ p_1 ~~> a ∗ p_2 ~~> c ∗
      MLSeg pre s c ∗ MList rest c ∗ MList pre.reverse a)
    (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
  · exact InvImage.wf _ wellFounded_lt
  · xsimp [(!L.isEmpty), L, ([] : List val), s, val_loc null]
    all_goals try simp only [MLSeg, MList, List.reverse_nil, List.length_nil]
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
    simp only [MList.eq_2]
    xpull; intro q r ⟨hc, hq⟩; subst hc
    xapp triple_get
    xstep triple_get
    xstep triple_ptr_add
    xstep triple_get
    xstep triple_get
    xstep triple_add
    xstep triple_set
    xstep triple_get
    xstep mk_node_spec
    intro n hn
    xstep triple_set
    xapp triple_set
    obtain ⟨rfl, hn⟩ := hn
    rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega]
    xchange (MLSeg_snoc pre s q x x_1 hq)
    xchange (MList_cons_intro n x x_2 pre.reverse hn)
    rw [show x :: pre.reverse = (pre ++ [x]).reverse by simp,
      show (pre.length : ℤ) + 1 = ((pre ++ [x]).length : ℤ) by simp]
    xsimp [(!X'.isEmpty), X', pre ++ [x], x_1, val_loc n]
    all_goals first | (show X'.length < (x :: X').length; simp) | simp
  · intro w; try dsimp only
    xpull; intro rest pre c a ⟨hL, hb0⟩
    obtain rfl : rest = [] := by cases rest; rfl; simp at hb0
    simp only [List.append_nil] at hL; subst hL
    simp only [MList.eq_1]; xpull
    xchange (MLSeg_null L s)
    xchange (MList_null_iff L.reverse a); intro hnull
    apply wp_of_wpgen; rw [wpgen]
    xapp triple_get
    xstep triple_get
    xstep triple_eq
    xif
    { intro he
      have hL : L = [] := by simpa [is_true, hnull] using he
      subst hL
      simp only [List.reverse_nil, List.length_nil, Nat.cast_zero]
      have hal := triple_alloc_n 1 (by omega)
      xstep hal
      intro a ⟨ha, hanull⟩; subst ha
      simp only [Int.natAbs_one, make_list, hrange_succ]
      xstep triple_set
      xval
      xchange (harray_of_cells [] a)
      xsimp [a, x] }
    { intro he
      have hne : L.reverse ≠ [] := by simpa [is_true, hnull] using he
      obtain ⟨init, rest, hR⟩ := List.exists_cons_of_ne_nil hne
      have hlen : L.length = rest.length + 1 := by rw [← List.length_reverse, hR]; simp
      xchange (show MList L.reverse x ==> MList (init :: rest) x by rw [hR]; exact himpl_refl _)
      simp only [MList.eq_2, hstar_hexists]; xpull; intro q r ⟨hq1, hq⟩; subst hq1
      xwp
      xapp triple_get
      xstep triple_ptr_add
      xstep triple_get
      xstep triple_add
      have hal := triple_alloc_n ((L.length : ℤ) + 1) (by omega)
      xstep hal
      intro a ⟨ha, hanull⟩; subst ha
      rw [show ((L.length : ℤ) + 1).natAbs = L.length + 1 by omega]
      simp only [make_list, hrange_succ]
      xstep triple_set
      rw [← wp_equiv, make_list_eq_replicate]
      xchange (harray_of_cells_replicate L.length val_uninit a)
      rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega,
        show List.replicate L.length val_uninit =
          List.replicate (0 : ℤ).toNat x ++ List.replicate (L.length - (0 : ℤ).toNat) val_uninit by simp]
      -- `Array.make n init`
      -- (the invariant carries the whole heap: no frame around the loop)
      xfor (fun k => harray (List.replicate k.toNat x ++ List.replicate (L.length - k.toNat) val_uninit) a ∗
        (q ~~> x ∗ (q + 1) ~~> x_1 ∗ p_1 ~~> q ∗ p ~~> val_int L.length ∗ p_2 ~~> val_loc null ∗
          MList L s ∗ MList rest x_1))
      { intro k h1 h2
        have hs := triple_array_set
          (List.replicate k.toNat x ++ List.replicate (L.length - k.toNat) val_uninit) a k x
          (by simp; omega)
        rw [← set_replicate_fill x val_uninit L.length k h1 (by omega)]
        exact triple_frame _ _ _ _ hs }
      { intro v2; try dsimp only
        rw [show ((L.length : ℤ)).toNat = L.length by omega, Nat.sub_self, List.replicate_zero,
          List.append_nil]
        xstep triple_sub
        xref
        xstep triple_set
        obtain rfl : rest = L.reverse.tail := by rw [hR]; rfl
        rw [show List.replicate L.length x =
          List.replicate (L.length - 1 - ([] : List val).length) x ++ (([] : List val).reverse ++ [x]) by
            rw [hlen]; simp [List.replicate_succ']]
        replace hR : L.reverse.head? = some x := by rw [hR]; rfl
        replace hlen : 0 < L.length := by omega
        -- loop 2 (`List.fold_left` over `rest`): fill the array from the end
        xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
        xchange (MLSeg_single q x x_1 hq)
        -- `MLSeg (x :: pre) q c`: the traversed part of `ls = init :: rest`
        eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (X : List val) => ∃ʰ (pre : List val) (c : val),
            ⌜L.reverse.tail = pre ++ X ∧ b = !X.isEmpty⌝ ∗ p_3 ~~> val_int ((L.length : ℤ) - 2 - pre.length) ∗
            p_2 ~~> c ∗ MLSeg (x :: pre) (val_loc q) c ∗ MList X c ∗
            harray (List.replicate (L.length - 1 - pre.length) x ++ (pre.reverse ++ [x])) a ∗
            p_1 ~~> q ∗ p ~~> val_int L.length ∗ MList L s)
          (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
        · exact InvImage.wf _ wellFounded_lt
        · xsimp [(!L.reverse.tail.isEmpty), L.reverse.tail, ([] : List val), x_1]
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
          simp only [MList.eq_2, hstar_hexists]
          xpull
          intro q' r' ⟨hc, hq'⟩; subst hc
          have hl2 : L.length = pre.length + X'.length + 2 := by
            have := congrArg List.length hL; simp at this; omega
          have hs := fun i v (h : 0 ≤ i ∧ i < _) => triple_array_set
            (List.replicate (L.length - 1 - pre.length) x ++ (pre.reverse ++ [x])) a i v h
          xapp triple_get
          xstep triple_get
          xstep triple_ptr_add
          xstep triple_get
          xstep triple_get
          xstep hs
          all_goals try (constructor <;> (simp <;> omega))
          xstep triple_sub
          xstep triple_set
          xapp triple_set
          rw [show ((q' : ℤ) + 1).natAbs = q' + 1 by omega,
            show ((L.length : ℤ) - 2 - pre.length).natAbs = (L.length - 1 - pre.length) - 1 by omega,
            set_replicate_append x x_2 (L.length - 1 - pre.length) (pre.reverse ++ [x]) (by omega)]
          xchange (MLSeg_snoc (x :: pre) (val_loc q) q' x_2 x_3 hq')
          try rw [List.cons_append]
          rw [show L.length - 1 - pre.length - 1 = L.length - 1 - (pre ++ [x_2]).length by simp; omega,
            show x_2 :: (pre.reverse ++ [x]) = (pre ++ [x_2]).reverse ++ [x] by simp,
            show (L.length : ℤ) - 2 - pre.length - 1 = (L.length : ℤ) - 2 - ((pre ++ [x_2]).length : ℕ) by
              simp; omega]
          xsimp [(!X'.isEmpty), X', pre ++ [x_2], x_3]
          all_goals first | (show X'.length < (x_2 :: X').length; simp) | (rw [hL]; simp) | simp
        · intro w2; try dsimp only
          xpull; intro X pre c ⟨hL, hb⟩
          obtain rfl : X = [] := by cases X; rfl; simp at hb
          simp only [List.append_nil] at hL
          have hR' : L.reverse = x :: pre := by rw [← hL]; exact List.eq_cons_of_mem_head? hR
          have hL' : L = pre.reverse ++ [x] := by rw [← List.reverse_reverse L, hR']; simp
          have hlen' : L.length = pre.length + 1 := by rw [hL']; simp
          rw [show L.length - 1 - pre.length = 0 by omega, List.replicate_zero, List.nil_append, ← hL']
          simp only [MList.eq_1]; xpull
          xchange (MLSeg_null (x :: pre) (val_loc q))
          rw [← hR']
          xval
          xsimp [a, val_loc q] } }
  get_xsimp_time
  end_time!

end Lang
