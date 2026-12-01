import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `array_partition` (resources/array_partition/array_partition_new.ml):
    split an array into the elements satisfying `p` and the others. The
    intermediate OCaml lists + `Array.of_list` become a counting pass, allocation
    of both result arrays, and a filling pass. The second component of the result
    pair is returned through the out-parameter `out`. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def array_partition :=
  fun f a N out =>
    ref nt := 0 in
    for i in [0:N] {
      let x := a[i] in
      let b := f x in
      if b then
        (let k := !nt in
        let k1 := k + 1 in
        nt := k1)
      else ()
    };
    let t := !nt in
    let e := N - t in
    let t1 := t + 1 in
    let ta := alloc t1 in
    ta := t;
    let e1 := e + 1 in
    let fa := alloc e1 in
    fa := e;
    ref it := 0 in
    ref jf := 0 in
    for i in [0:N] {
      let x := a[i] in
      let b := f x in
      if b then
        (let k := !it in
        val_array_set ta k x;
        let k1 := k + 1 in
        it := k1)
      else
        (let k := !jf in
        val_array_set fa k x;
        let k1 := k + 1 in
        jf := k1)
    };
    out := fa;
    ta

lemma array_partition_spec (f : val) (fp : val → Bool) (a : loc) (l : List val) (N : ℤ)
    (out : loc) (w : val) (hN : N = l.length)
    (Hf : ∀ x, { ⌜True⌝ } [f x] { b, ⌜b = fp x⌝ }) :
    { harray l a ∗ out ~~> w }
    [ array_partition f a N out ]
    { v, ∃ʰ (pt pf : loc), ⌜v = val_loc pt⌝ ∗ harray (l.filter fp) pt ∗ out ~~> pf ∗
          harray (l.filter (fun x => !fp x)) pf ∗ harray l a } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xfor (fun i => harray l a ∗ p ~~> val_int ((l.take i.toNat).filter fp).length)
  { intro i h1 h2
    xwp; xapp triple_array_get
    xstep Hf
    xif
    { intro hb
      xstep triple_get
      xstep triple_add
      xapp triple_set
      rw [filter_take_succ_toNat l fp i h1 h2, hb]
      simp only [ite_true, List.length_append, List.length_singleton]
      push_cast; xsimp }
    { intro hb
      xval
      xsimp
      rw [filter_take_succ_toNat l fp i h1 h2, hb]; simp } }
  { intro v; try dsimp only
    have hlen := List.length_eq_length_filter_add (l := l) fp
    rw [show ((l.length : ℤ)).toNat = l.length by omega, List.take_length]
    apply wp_of_wpgen; rw [wpgen]
    xapp triple_get
    xstep triple_sub
    xstep triple_add
    have hal1 := triple_alloc_n ((l.filter fp).length + 1) (by omega)
    xstep hal1
    intro ta ⟨hta, htanull⟩; subst hta
    rw [show (((l.filter fp).length : ℤ) + 1).natAbs = (l.filter fp).length + 1 by omega]
    simp only [make_list, hrange_succ]
    xstep triple_set
    xstep triple_add
    have hal2 := triple_alloc_n ((l.length : ℤ) - (l.filter fp).length + 1) (by omega)
    xstep hal2
    intro fa ⟨hfa, hfanull⟩; subst hfa
    rw [show ((l.length : ℤ) - (l.filter fp).length + 1).natAbs =
          (l.filter (fun x => !fp x)).length + 1 by omega,
        show ((l.length : ℤ) - (l.filter fp).length) = ((l.filter (fun x => !fp x)).length : ℤ) by omega]
    simp only [make_list, hrange_succ]
    xstep triple_set
    rw [← wp_equiv, make_list_eq_replicate, make_list_eq_replicate]
    xchange (harray_of_cells_replicate (l.filter fp).length val_uninit ta)
    xchange (harray_of_cells_replicate (l.filter (fun x => !fp x)).length val_uninit fa)
    xref
    xref
    xfor (fun i => harray l a ∗
      p_1 ~~> val_int ((l.take i.toNat).filter fp).length ∗
      p_2 ~~> val_int ((l.take i.toNat).filter (fun x => !fp x)).length ∗
      harray ((l.take i.toNat).filter fp ++ List.replicate
        ((l.filter fp).length - ((l.take i.toNat).filter fp).length) val_uninit) ta ∗
      harray ((l.take i.toNat).filter (fun x => !fp x) ++ List.replicate
        ((l.filter (fun x => !fp x)).length - ((l.take i.toNat).filter (fun x => !fp x)).length) val_uninit) fa)
    { intro i h1 h2
      have hgi := List.getD_natAbs_eq l i h1 h2
      have hT := filter_take_succ_toNat l fp i h1 h2
      have hF := filter_take_succ_toNat l (fun x => !fp x) i h1 h2
      xwp; xapp triple_array_get
      xstep Hf
      xif
      { intro hb
        have hlt := length_filter_take_lt l fp i.toNat (by omega) (by rw [← hgi]; exact hb)
        have hs := fun j v (h : 0 ≤ j ∧ j < _) => triple_array_set
          ((l.take i.toNat).filter fp ++ List.replicate
            ((l.filter fp).length - ((l.take i.toNat).filter fp).length) val_uninit) ta j v h
        xstep triple_get
        xstep hs
        all_goals try (constructor <;> (simp <;> omega))
        xstep triple_add
        xapp triple_set
        rw [replicate_set_zero _ _ _ (by omega), hT, hF, hb]
        simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil,
          List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
        rw [show (l.filter fp).length - ((l.take i.toNat).filter fp).length - 1 =
              (l.filter fp).length - (((l.take i.toNat).filter fp).length + 1) by omega]
        push_cast; xsimp }
      { intro hb
        have hlt := length_filter_take_lt l (fun x => !fp x) i.toNat (by omega)
          (by rw [← hgi]; simp [hb])
        have hs := fun j v (h : 0 ≤ j ∧ j < _) => triple_array_set
          ((l.take i.toNat).filter (fun x => !fp x) ++ List.replicate
            ((l.filter (fun x => !fp x)).length -
              ((l.take i.toNat).filter (fun x => !fp x)).length) val_uninit) fa j v h
        xstep triple_get
        xstep hs
        all_goals try (constructor <;> (simp <;> omega))
        xstep triple_add
        xapp triple_set
        rw [replicate_set_zero _ _ _ (by omega), hT, hF, hb]
        simp only [ite_true, Bool.not_false, Bool.false_eq_true, ite_false, List.append_nil,
          List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
        rw [show (l.filter (fun x => !fp x)).length - ((l.take i.toNat).filter (fun x => !fp x)).length - 1 =
              (l.filter (fun x => !fp x)).length -
                (((l.take i.toNat).filter (fun x => !fp x)).length + 1) by omega]
        push_cast; xsimp } }
    { intro v2; try dsimp only
      rw [show ((l.length : ℤ)).toNat = l.length by omega, List.take_length]
      simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
      apply wp_of_wpgen; rw [wpgen]
      xapp triple_set
      xval
      xsimp [ta, fa] } }
  get_xsimp_time
  end_time!

end Lang
