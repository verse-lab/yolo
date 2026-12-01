import Mathlib.Data.Int.Interval
import Mathlib.Tactic

import SPLean.Theories.WP1
import SPLean.Theories.Lang
import SPLean.Theories.Arrays

/-! Shared setup for the ports of the Sisyphus benchmarks
    (https://github.com/verse-lab/sisyphus/tree/master/benchmarks). -/

open Theories prim val trm

#hint_xapp triple_get
#hint_xapp triple_set
#hint_xapp triple_lt
#hint_xapp triple_gt
#hint_xapp triple_add
#hint_xapp triple_sub
#hint_xapp triple_neq
#hint_xapp triple_neg

set_option Elab.async false

/-! ## List lemmas used by the specifications -/

lemma List.take_succ_toNat {α} (l : List α) (i : ℤ) (h0 : 0 ≤ i) (hi : i < l.length) :
    l.take (i + 1).toNat = l.take i.toNat ++ [l[i.toNat]'(by omega)] := by
  rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem (by omega)]
  rfl

lemma List.getD_natAbs_eq {α} [Inhabited α] (l : List α) (i : ℤ) (h0 : 0 ≤ i) (hi : i < l.length) :
    l[i.natAbs]?.getD default = l[i.toNat]'(by omega) := by
  rw [show i.natAbs = i.toNat by omega, List.getElem?_eq_getElem (by omega)]; rfl

lemma List.any_take_succ_toNat {α} [Inhabited α] (l : List α) (p : α → Bool) (i : ℤ)
    (h0 : 0 ≤ i) (hi : i < l.length) :
    (l.take (i + 1).toNat).any p = ((l.take i.toNat).any p || p (l[i.natAbs]?.getD default)) := by
  rw [List.getD_natAbs_eq l i h0 hi, show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem (by omega), List.any_append]
  simp only [Option.toList_some, List.any_cons, List.any_nil, Bool.or_false]
