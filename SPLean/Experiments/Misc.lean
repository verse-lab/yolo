

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

import SPLean.Theories.WP1
import SPLean.Theories.Lang
import SPLean.Theories.ArraysFun

section find_index

open Theories prim val trm

set_option linter.unusedTactic false


/- First we put simple triple lemmas into our hint data base
   Those lemmas tell how to symbolically advance basic language instructions -/

#hint_xapp triple_get
#hint_xapp triple_lt
#hint_xapp triple_sub
#hint_xapp triple_neq
#hint_xapp triple_arrayFun_length
#hint_xapp triple_harrayFun_get


namespace Lang

set_option hsimp.verify true
set_option hsimp.yolo false

set_option Elab.async false


#time
lemma f:
 (H8-∗ emp) ∗ H23 ∗ H33∗ ((H1 -∗ (x~~>2)) -∗ H5) ∗ (H1 -∗ (x~~>val_int (1+1)))  ∗ H24 ∗ H11 ∗ (H1 ∗ H2 ∗ ((H1 ∗ H3) -∗ (H4 -∗ H5)))  ∗ (H2 -∗ H3) ∗ H4 ∗ H25==> H5 ∗  ((H11 -∗ H8) -∗ H5) ∗ H23 ∗ H24 ∗ H25 ∗ (H22 -∗ H22) ∗ H33 ∗ (H11 -∗ H11):=
by
  xsimp'

/- This is DSL term declaration. For now we only support reasoning about terms in SSA-normal form -/
lang_def incr :=
  fun p =>
    let x := !p in
    let x := x + 1 in
    p := x

-- set_option pp.all true in #print incr

/- We can extend the syntax of our languge on the fly with a new Theories operation [incr] -/
syntax "++" : uop
macro_rules
  | `([lang| ++ $a:lang]) => `(trm.trm_app incr [lang| $a])
@[app_unexpander incr] def unexpandIncr : Lean.PrettyPrinter.Unexpander := fun _ => `([uop| ++])

#hint_xapp triple_add -- add a triple lemma for pure addition to a hint database

@[xapp] -- Another way to add a triple lemma to a hint database
lemma incr_spec (p : loc) (n : Int) :
  { p ~~> n }
  [ ++p ]
  { p ~~> val_int (n + 1) } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xstep triple_get -- Tactic for a one step of symbolic execution;
                   -- You can pass a specific triple lemma to guide the symbolic execution
  xstep            -- Or you can let the tactic choose the lemma for a current pgrogram from [xapp] hint database
  xstep

  get_xsimp_time
  end_time!



lang_def add_pointer :=
  fun p q =>
    let m := !q in
    for i in [0:m] {
      ++p
    }; !p





lemma add_pointer_spec (p q : loc) (n m : Int) (_ : m >= 0) :
  { p ~~> n ∗ q ~~> m }
  [ add_pointer p q ]
  { v, ⌜v = n+m⌝ ∗ ⊤  } := by
    test_mode_init_current_position

    init_xsimp_time
    start_time!
    xstep
    -- Tactic for a [for]-loop. This tactic should be supplied with a loop invariant [I].
    -- In this case [I] only captures a piece of the state, relevant to the loop body.
    -- The rest of the state would be framed automatically
    xfor (fun i => p ~~> n + i)
    { move=>*;
      xapp
      xsimp'
      omega
    }
    move=> ? /=
    xapp
    xsimp'



    get_xsimp_time
    end_time!



/- find_index: returns the index of the first occurence of `target` in
   `arr` or `size(arr)` if `target` is not an element of `arr` -/
lang_def findIdx :=
  fun arr target Z N =>
    ref ind := Z in
    while (
      let ind    := !ind in
      let indLN  := ind < N in
      if indLN then
        let arrind := arr[ind] in
        arrind != target
      else false) {
        ++ind
    };
    !ind

attribute [simp] is_true

set_option maxHeartbeats 1700000


--set_option hsimp.verify true
#time
lemma findIdx_spec (arr : loc) (f : ℤ -> ℝ) (target : ℝ)
  (z n : ℤ) (_ : z <= n) (_ : 0 <= z) (N : ℕ) (_ : n <= N) :
  Set.InjOn f ⟦z, n⟧ ->
  target ∈ f '' ⟦z, n⟧ ->
  { arr(arr, i in N => f i) }
  [ findIdx arr target z n ]
  { v, ⌜ v = f.invFunOn ⟦z, n⟧ target ⌝ ∗ arr(arr, i in N => f i) } := by

  start_prove_with_nwo
  init_xsimp_time
  start_time!




  move=> inj fin
  xref;
  let cond := fun i : ℤ => (i < n ∧ f.invFunOn ⟦z, n⟧ target != i)
  xwhile_up (fun b i =>
    ⌜z <= i ∧ i <= n ∧ target ∉ f '' ⟦z, i⟧⌝ ∗
    p ~~> i ∗
    ⌜cond i = b⌝ ∗
    arr(arr, x in N => f x)) N

  { xsimp'[(decide (cond z))]=> //; }
  { move=> b i
    xstep=> ?; srw cond /== => condE
    xstep
    xif=> //== iL
    { xstep; rotate_right
      { omega }
      xstep; xsimp'=> //==
      scase: b condE=> /==
      { move=> /(_ iL) <-; apply Function.invFunOn_eq=> // }
      move=> condF /[swap] => H
      intro hfi
      apply H
      have hi_ico : i ∈ Set.Ico z n := ⟨by omega, by omega⟩
      rw [← hfi]
      have hinv_eq := Function.invFunOn_apply_eq (f := f) (s := Set.Ico z n) (a := i) hi_ico
      have hinv_mem := Function.invFunOn_mem (f := f) (s := Set.Ico z n) ⟨i, hi_ico, rfl⟩
      have helper : ((Finset.Ico z n : Finset ℤ) : Set ℤ) = Set.Ico z n := by aesop
      have hinv_mem' : Function.invFunOn f (Set.Ico z n) (f i) ∈ ↑(Finset.Ico z n) := by
        simp [helper]; exact hinv_mem
      have hi_mem : i ∈ ↑(Finset.Ico z n) := by
        simp [helper]; exact hi_ico
      exact inj hinv_mem' hi_mem hinv_eq }
    xval; xsimp'=> //
    scase: b condE=> //==; omega }
  { move=> i;
    xapp=> /== ?? fE; srw cond /== => ? fInvE
    xsimp' [(decide (cond (i + 1))), i+1]=> //


    { move=> ⟨|⟨|⟩⟩ <;> try omega
      move=> j *; scase: [j = i]=> [?|->]
      { apply fE <;> omega }
      move: fInvE=> /[swap] <-; srw Function.invFunOn_app_eq // }
    { omega }
    srw cond /== }
  move=> hv /=; xsimp'=> i ?; srw cond=> /== fE
  xapp; xsimp'[val_int i]
  srw fE //; scase: [i = n] => [|?] //; omega


  get_xsimp_time
  end_time!


lemma findIdx_spec' (arr : loc) (f : Int -> ℝ)
  (z n : ℤ) (_ : z <= n) (_ : 0 <= z) (N : ℕ) (_ : n <= N) :
  Set.InjOn f ⟦z, n⟧ ->
  i ∈ ⟦z, n⟧ ->
  { arr(arr, x in N => f x) }
  [ findIdx arr ⟨f i⟩ z n ]
  { v, ⌜ v = i ⌝ ∗ arr(arr, x in N => f x) } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!

  move=> inj iin
  xapp findIdx_spec; xsimp'=> /=
  assumption
  aesop
  have helper : ((Finset.Ico z n : Finset ℤ) : Set ℤ) = Set.Ico z n := by aesop
  rw[← helper] at *
  rw [Function.invFunOn_app_eq f inj iin];

  get_xsimp_time
  end_time!


/-
-⋆
h∀
-/
