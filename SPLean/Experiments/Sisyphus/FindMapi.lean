import SPLean.Experiments.Sisyphus.Common

/-! Sisyphus benchmark `array_find_mapi` (resources/find_mapi/find_mapi_new.ml):
    the first `Some` result of `f i a.(i)`. Options are encoded as values
    (`None ↦ ()`, `Some v ↦ v`, see `optEnc`); `f` must not return `Some ()`. -/

open Theories prim val trm

namespace Lang

set_option hsimp.verify false
set_option hsimp.yolo true

lang_def find_mapi :=
  fun a f N =>
    ref res := () in
    ref stop := false in
    for i in [0:N] {
      let s := !stop in
      if s then () else
        let x := a[i] in
        let r := f i x in
        let found := r != () in
        if found then res := r; stop := true else ()
    };
    !res

lemma find_mapi_spec (a : loc) (f : val) (l : List val) (fp : ℤ → val → Option val) (N : ℤ)
    (hN : N = l.length)
    (hfp : ∀ i x, fp i x ≠ some val.val_unit)
    (Hf : ∀ (i : ℤ) x, { ⌜True⌝ } [f i x] { r, ⌜r = optEnc (fp i x)⌝ }) :
    { harray l a }
    [ find_mapi a f N ]
    { v, ⌜v = optEnc (list_find_mapi fp l)⌝ ∗ harray l a } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xref
  xref
  xfor (fun i => harray l a ∗ p ~~> optEnc (findMapN l fp i.toNat) ∗
                  p_1 ~~> val_bool (findMapN l fp i.toNat).isSome)
  { intro i h1 h2
    xstep triple_get
    xif
    { intro hs
      xval
      xsimp'
      all_goals (have hu := hfp i (l[i.natAbs]?.getD default); rw [findMapN_succ_toNat l fp i h1]; cases ho : findMapN l fp i.toNat <;> cases hq : fp i (l[i.natAbs]?.getD default) <;> simp_all [optEnc, is_true]) }
    { intro hs
      xwp; xapp triple_array_get
      xwp; xapp Hf
      xstep triple_neq
      xif
      { intro hr
        xstep triple_set
        xstep triple_set
        xsimp'
        all_goals (have hu := hfp i (l[i.natAbs]?.getD default); rw [findMapN_succ_toNat l fp i h1]; cases ho : findMapN l fp i.toNat <;> cases hq : fp i (l[i.natAbs]?.getD default) <;> simp_all [optEnc, is_true]) }
      { intro hr
        xval
        xsimp'
        all_goals (have hu := hfp i (l[i.natAbs]?.getD default); rw [findMapN_succ_toNat l fp i h1]; cases ho : findMapN l fp i.toNat <;> cases hq : fp i (l[i.natAbs]?.getD default) <;> simp_all [optEnc, is_true]) } } }
  { intro v; dsimp only
    xapp triple_get
    xsimp'
    rfl }
  get_xsimp_time
  end_time!

end Lang
