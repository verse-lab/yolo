import SPLean.Experiments.Sisyphus.Common

/-! Sisyphus benchmark `array_foldi` (resources/array_foldi/array_foldi_new.ml):
    left fold with index over an array; `array_iteri` is rendered as a `for` loop. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def array_foldi :=
  fun a init f N =>
    ref acc := init in
    for i in [0:N] {
      let x := a[i] in
      let c := !acc in
      let r := f i x c in
      acc := r
    };
    !acc

lemma array_foldi_spec (a : loc) (init f : val) (l : List val) (fp : ℤ → val → val → val) (N : ℤ)
    (hN : N = l.length)
    (Hf : ∀ (i : ℤ) x c, 0 ≤ i ∧ i < l.length → { ⌜True⌝ } [f i x c] { r, ⌜r = fp i x c⌝ }) :
    { harray l a }
    [ array_foldi a init f N ]
    { v, ⌜v = list_foldi l init fp⌝ ∗ harray l a } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xfor (fun i => harray l a ∗ p ~~> foldiN l init fp i.toNat)
  { intro i h1 h2
    xwp; xapp triple_array_get
    xwp; xapp triple_get
    xwp; xapp Hf
    xapp triple_set
    xsimp'
    first | exact foldiN_succ_toNat _ _ _ _ h1 | exact (foldiN_succ_toNat _ _ _ _ h1).symm }
  { intro v; dsimp only
    xapp triple_get
    xsimp'
    rfl }
  get_xsimp_time
  end_time!

end Lang
