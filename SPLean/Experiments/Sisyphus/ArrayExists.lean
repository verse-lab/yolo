import SPLean.Experiments.Sisyphus.Common

/-! Sisyphus benchmark `array_exists` (resources/array_exists/array_exists_new.ml):
    does some element of the array satisfy `f`? The `until_upto` combinator is
    rendered as a `for` loop with a result reference. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def array_exists :=
  fun a f N =>
    ref res := false in
    for i in [0:N] {
      let el := a[i] in
      let b := f el in
      if b then res := true else ()
    };
    !res

lemma array_exists_spec (a : loc) (f : val) (l : List val) (fp : val → Bool) (N : ℤ)
    (hN : N = l.length)
    (Hf : ∀ x, { ⌜True⌝ } [f x] { b, ⌜b = fp x⌝ }) :
    { harray l a }
    [ array_exists a f N ]
    { v, ⌜v = l.any fp⌝ ∗ harray l a } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xfor (fun i => harray l a ∗ p ~~> val_bool ((l.take i.toNat).any fp))
  { intro i h1 h2
    xwp; xapp triple_array_get
    xwp; xapp Hf
    xif
    { intro hb
      xapp triple_set
      xsimp'
      rw [← List.any_eq_true, List.any_take_succ_toNat _ _ _ h1 h2, hb, Bool.or_true] }
    { intro hb
      xval
      xsimp'
      rw [List.any_take_succ_toNat _ _ _ h1 h2, hb, Bool.or_false] } }
  { intro v; dsimp only
    xapp triple_get
    xsimp'
    simp }
  get_xsimp_time
  end_time!

end Lang
