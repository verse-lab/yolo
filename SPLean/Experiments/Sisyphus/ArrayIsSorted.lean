import SPLean.Experiments.Sisyphus.Common

/-! Sisyphus benchmark `array_is_sorted` (resources/array_is_sorted/array_is_sorted_new.ml).
    The `while_downto` scan over adjacent pairs is rendered as an upward `for` loop. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def array_is_sorted :=
  fun a N =>
    let c := N = 0 in
    if c then true else
      ref res := true in
      for i in [1:N] {
        let x := a[i] in
        let j := i - 1 in
        let y := a[j] in
        let b := y > x in
        if b then res := false else ()
      };
      !res

lemma array_is_sorted_spec (a : loc) (l : List ℤ) (N : ℤ) (hN : N = l.length) :
    { harray (l.map val_int) a }
    [ array_is_sorted a N ]
    { v, ⌜v = list_is_sorted l⌝ ∗ harray (l.map val_int) a } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xstep triple_eq
  xif
  { intro hc
    xval
    xsimp'
    simp [is_true] at hc; subst hc; rfl }
  { intro hc
    xref
    have hl : l ≠ [] := by simpa [is_true] using hc
    have hl' := List.length_pos_iff.mpr hl
    xfor (fun i => harray (l.map val_int) a ∗ p ~~> val_bool (sortedUpto l i.toNat))
    { intro i h1 h2
      have gi := triple_array_get_int l a i ⟨by omega, by omega⟩
      have gj := triple_array_get_int l a (i - 1) ⟨by omega, by omega⟩
      xwp; xapp gi
      xstep triple_sub
      xwp; xapp gj
      xstep triple_gt
      xif
      { intro hb
        xapp triple_set
        xsimp'
        rw [sortedUpto_succ_toNat l i h1, show (i - 1).toNat = i.toNat - 1 by omega]
        simp only [decide_eq_true_eq] at hb; simp [not_le.mpr hb] }
      { intro hb
        xval
        xsimp'
        rw [sortedUpto_succ_toNat l i h1, show (i - 1).toNat = i.toNat - 1 by omega]
        simp only [decide_eq_false_iff_not, not_lt] at hb; simp [hb] } }
    { intro v; dsimp only
      xapp triple_get
      xsimp'
      rfl } }
  get_xsimp_time
  end_time!

end Lang
