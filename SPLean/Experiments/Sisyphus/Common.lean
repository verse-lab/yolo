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

/-! ## Indexed folds -/

/-- `fp (n-1) xₙ₋₁ (… (fp 0 x₀ init))` over the first `n` items of `l`. -/
def foldiN {α β} [Inhabited α] (l : List α) (init : β) (fp : ℤ → α → β → β) (n : ℕ) : β :=
  (List.range n).foldl (fun acc (i : ℕ) => fp i (l[i]?.getD default) acc) init

/-- `list_foldi l init fp` (Sisyphus' `List.foldi`). -/
def list_foldi {α β} [Inhabited α] (l : List α) (init : β) (fp : ℤ → α → β → β) : β :=
  foldiN l init fp l.length

lemma foldiN_succ {α β} [Inhabited α] (l : List α) (init : β) (fp : ℤ → α → β → β) (n : ℕ) :
    foldiN l init fp (n + 1) = fp n (l[n]?.getD default) (foldiN l init fp n) := by
  simp [foldiN, List.range_succ, List.foldl_append]

lemma foldiN_succ_toNat {α β} [Inhabited α] (l : List α) (init : β) (fp : ℤ → α → β → β)
    (i : ℤ) (h0 : 0 ≤ i) :
    foldiN l init fp (i + 1).toNat = fp i (l[i.natAbs]?.getD default) (foldiN l init fp i.toNat) := by
  rw [show (i + 1).toNat = i.toNat + 1 by omega, foldiN_succ,
      show (i.toNat : ℤ) = i by omega, show i.natAbs = i.toNat by omega]

/-! ## Integer arrays -/

lemma triple_array_get_int (L : List ℤ) (p : loc) (i : ℤ) :
    0 ≤ i ∧ i < L.length →
    triple (trm_app val_array_get p i) (harray (L.map val_int) p)
      (fun r ↦ ⌜r = val_int (L[i.toNat]?.getD 0)⌝ ∗ harray (L.map val_int) p) := by
  intro h
  have e : (L.map val_int)[i.natAbs]! = val_int (L[i.toNat]?.getD 0) := by
    rw [show i.natAbs = i.toNat by omega, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega)]
    rfl
  apply triple_conseq _ _ _ _ _ (triple_array_get (L.map val_int) p i (by simpa using h))
  · xsimp
  · intro r; rw [e]; xsimp

/-- All adjacent pairs among the first `n` items are ordered. -/
def sortedUpto (l : List ℤ) (n : ℕ) : Bool :=
  (List.range n).all fun k => k == 0 || decide (l[k - 1]?.getD 0 ≤ l[k]?.getD 0)

/-- Sisyphus' `is_sorted` on integer lists. -/
def list_is_sorted (l : List ℤ) : Bool := sortedUpto l l.length

lemma sortedUpto_one (l : List ℤ) : sortedUpto l 1 = true := by simp [sortedUpto]

lemma sortedUpto_succ_toNat (l : List ℤ) (i : ℤ) (h1 : 1 ≤ i) :
    sortedUpto l (i + 1).toNat =
      (sortedUpto l i.toNat && decide (l[(i - 1).toNat]?.getD 0 ≤ l[i.toNat]?.getD 0)) := by
  rw [show (i + 1).toNat = i.toNat + 1 by omega, show (i - 1).toNat = i.toNat - 1 by omega]
  have h : (i.toNat == 0) = false := by simp; omega
  simp [sortedUpto, List.range_succ, h]

/-! ## Options (encoded as values: `none ↦ ()`, `some v ↦ v`) -/

def optEnc : Option val → val
  | none => val.val_unit
  | some v => v

/-- First `some` among `fp k xₖ` for the first `n` items. -/
def findMapN {α β} [Inhabited α] (l : List α) (fp : ℤ → α → Option β) (n : ℕ) : Option β :=
  (List.range n).foldl (fun acc (k : ℕ) => acc.orElse fun _ => fp k (l[k]?.getD default)) none

/-- Sisyphus' `list_find_mapi`. -/
def list_find_mapi {α β} [Inhabited α] (fp : ℤ → α → Option β) (l : List α) : Option β :=
  findMapN l fp l.length

lemma findMapN_succ_toNat {α β} [Inhabited α] (l : List α) (fp : ℤ → α → Option β) (i : ℤ)
    (h0 : 0 ≤ i) :
    findMapN l fp (i + 1).toNat =
      (findMapN l fp i.toNat).orElse fun _ => fp i (l[i.natAbs]?.getD default) := by
  rw [show (i + 1).toNat = i.toNat + 1 by omega, show i.natAbs = i.toNat by omega]
  simp only [findMapN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show ((i.toNat : ℕ) : ℤ) = i by omega]

/-! ## Array allocation
    (SPLean's `triple_array_make` is unfinished/commented out; we build arrays
    from the unscoped `alloc` primitive: a header cell followed by the cells.) -/

lemma triple_alloc_n (n : ℤ) (hn : n ≥ 0) :
    triple (trm_app val_alloc (val_int n))
      emp
      (fun r ↦ ∃ʰ p, ⌜r = val_loc p ∧ p ≠ null⌝ ∗ hrange (make_list n.natAbs val_uninit) p) := by
  intro s hs
  apply eval.eval_alloc_prim _ _ _ hn
  intro p sb hsb hp hdj
  have hs' : s = ∅ := hs
  subst hs'; subst hsb
  simp only [Finmap.union_empty]
  apply hexists_intro _ p
  rw [hstar_hpure_l]
  exact ⟨⟨rfl, hp⟩, hrange_intro _ _⟩

lemma make_list_eq_replicate {α} (n : ℕ) (v : α) : make_list n v = List.replicate n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [make_list, ih, List.replicate_succ]

lemma hrange_succ (v : val) (L : List val) (p : loc) :
    hrange (v :: L) p = p ~~> v ∗ hrange L (p + 1) := rfl

/-- A header cell holding the length, followed by the cells, is an array. -/
lemma harray_of_cells (L : List val) (p : loc) :
    p ~~> val_int L.length ∗ hrange L (p + 1) ==> harray L p := by
  rw [harray_eq]
  apply himpl_hexists_r _ L.length
  apply himpl_hstar_hpure_r _ _ _ rfl
  have e := hseg_eq_hrange L p 0
  simp only [Nat.cast_zero, Nat.add_zero] at e
  rw [e, hheader_eq]
  xsimp

lemma filter_snoc_reverse {α} (p : α → Bool) (l : List α) (x : α) :
    ((l ++ [x]).filter p).reverse = if p x then x :: (l.filter p).reverse else (l.filter p).reverse := by
  by_cases h : p x <;> simp [List.filter_append, h]

lemma set_replicate_append {α} (u x : α) (m : ℕ) (R : List α) (hm : 0 < m) :
    (List.replicate m u ++ R).set (m - 1) x = List.replicate (m - 1) u ++ x :: R := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [List.replicate_succ', List.set_append_left]

lemma harray_of_cells_replicate (n : ℕ) (v : val) (p : loc) :
    p ~~> val_int n ∗ hrange (List.replicate n v) (p + 1) ==> harray (List.replicate n v) p := by
  have h := harray_of_cells (List.replicate n v) p
  rw [List.length_replicate] at h
  exact h

/-! ## Filters over prefixes (array_partition) -/

lemma set_append_replicate {α} (T : List α) (u x : α) (m : ℕ) (hm : 0 < m) :
    (T ++ List.replicate m u).set T.length x = (T ++ [x]) ++ List.replicate (m - 1) u := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [List.replicate_succ, List.set_append_right]

lemma filter_take_succ {α} (l : List α) (p : α → Bool) (i : ℕ) (hi : i < l.length) :
    (l.take (i + 1)).filter p = (l.take i).filter p ++ (if p l[i] then [l[i]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : p l[i] <;> simp only [List.filter_cons, List.filter_nil, h, ite_true, ite_false]

lemma length_filter_take_lt {α} (l : List α) (p : α → Bool) (i : ℕ) (hi : i < l.length)
    (h : p l[i] = true) : ((l.take i).filter p).length < (l.filter p).length := by
  have h1 : ((l.take (i+1)).filter p).length ≤ (l.filter p).length :=
    ((List.take_prefix (i+1) l).filter p).length_le
  rw [filter_take_succ l p i hi] at h1
  simp only [h, ite_true, List.length_append, List.length_singleton] at h1; omega

lemma filter_take_succ_toNat {α} [Inhabited α] (l : List α) (p : α → Bool) (i : ℤ)
    (h0 : 0 ≤ i) (hi : i < l.length) :
    (l.take (i + 1).toNat).filter p =
      (l.take i.toNat).filter p ++
        (if p (l[i.natAbs]?.getD default) then [l[i.natAbs]?.getD default] else []) := by
  rw [List.getD_natAbs_eq l i h0 hi, show (i + 1).toNat = i.toNat + 1 by omega]
  exact filter_take_succ l p i.toNat (by omega)

lemma replicate_set_zero {α} (u x : α) (m : ℕ) (hm : 0 < m) :
    (List.replicate m u).set 0 x = x :: List.replicate (m - 1) u := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [List.replicate_succ]

/-! ## Filling an array with one value (`Array.make`) -/

lemma set_replicate_fill {α} (x u : α) (n : ℕ) (k : ℤ) (h0 : 0 ≤ k) (hk : k < n) :
    (List.replicate k.toNat x ++ List.replicate (n - k.toNat) u).set k.natAbs x =
      List.replicate (k + 1).toNat x ++ List.replicate (n - (k + 1).toNat) u := by
  rw [show k.natAbs = (List.replicate k.toNat x).length by simp; omega,
    set_append_replicate _ _ _ _ (by omega)]
  rw [show (k + 1).toNat = k.toNat + 1 by omega, List.replicate_succ', List.append_assoc]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  congr 3
