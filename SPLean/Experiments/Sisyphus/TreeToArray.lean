import SPLean.Experiments.Sisyphus.Sll

/-! Sisyphus benchmark `tree_to_array` (resources/tree_to_array/tree_to_array_new.ml):
    an array holding the in-order elements of a (non-empty) binary tree.

    Deviations from the OCaml original (first-order rendering):
    * the immutable OCaml tree is a heap tree (`MTree`): a node is three cells
      (value, left, right), a `Leaf` has `null` children;
    * the recursive higher-order `Tree.tree_fold` is defunctionalised into a `while`
      loop over an explicit stack of pending subtrees (`StackT`, a linked list of
      tree pointers, popped cells are freed). Popping `Node (v, l, r)` pushes `r`,
      a freshly allocated `Leaf v` (standing for "visit `v`") and `l`; popping a leaf
      applies the folded function to its value. That function,
      `fun (i, acc) vl -> (i + 1, vl :: acc)`, is the helper `emit` (counter ref +
      heap list built with `mk_node`);
    * the traversal only reads the tree, but its cells (and the fresh leaves) are not
      tracked afterwards: they are abstracted into `Junk` (an opaque `⊤`), so the
      postcondition is `harray t.toList a ∗ ⊤` and does not give back `MTree t q`;
    * `Array.make len head` is `alloc` + header + a `for` loop storing `head`;
    * `List.fold_left` over `elts` is a `while` loop walking the list with the `acc`
      ref as cursor and the index in a ref (keeping the heap small enough for the
      verified `xsimp`, whose final reordering supports at most 10 heap atoms). -/

open Theories prim val trm

/-! ## Trees -/

/-- Sisyphus' `'a tree` (`Leaf of 'a | Node of 'a * 'a tree * 'a tree`). -/
inductive STree where
  | leaf (v : val)
  | node (v : val) (l r : STree)

namespace STree

/-- In-order elements (`tol` in Sisyphus' `Verify_tree.v`). -/
def toList : STree → List val
  | leaf v => [v]
  | node v l r => l.toList ++ v :: r.toList

/-- Sisyphus' `thead`. -/
def head : STree → val
  | leaf v => v
  | node v _ _ => v

/-- Termination measure of the traversal. -/
def weight : STree → ℕ
  | leaf _ => 1
  | node _ l r => l.weight + r.weight + 2

end STree

/-- Elements of a list of pending trees. -/
def tasksList : List STree → List val
  | [] => []
  | t :: ts => t.toList ++ tasksList ts

def tasksWeight : List STree → ℕ
  | [] => 0
  | t :: ts => t.weight + tasksWeight ts

/-- A tree node is three cells `p ~~> v ∗ (p+1) ~~> left ∗ (p+2) ~~> right`;
    a leaf has `null` children. -/
def MTree : STree → val → hProp
  | .leaf v, q => ∃ʰ (p : loc), ⌜q = val_loc p ∧ p ≠ null⌝ ∗
      p ~~> v ∗ (p + 1) ~~> val_loc null ∗ (p + 2) ~~> val_loc null
  | .node v l r, q => ∃ʰ (p : loc) (lp rp : val), ⌜q = val_loc p ∧ p ≠ null⌝ ∗
      p ~~> v ∗ (p + 1) ~~> lp ∗ (p + 2) ~~> rp ∗ MTree l lp ∗ MTree r rp

/-- The explicit stack of pending subtrees: a linked list of tree pointers. -/
def StackT : List STree → val → hProp
  | [], q => ⌜q = val_loc null⌝
  | t :: ts, q => ∃ʰ (p : loc) (tp r : val), ⌜q = val_loc p ∧ p ≠ null⌝ ∗
      p ~~> tp ∗ (p + 1) ~~> r ∗ MTree t tp ∗ StackT ts r

/-- The accumulator `(i, acc)` of the fold: a counter and a list (reversed). -/
def FoldAcc (D : List val) (cnt acc : loc) : hProp :=
  cnt ~~> val_int D.length ∗ ∃ʰ a, acc ~~> a ∗ MList D.reverse a

set_option hsimp.verify true

lemma MTree_nonnull (t : STree) (q : val) : MTree t q ==> MTree t q ∗ ⌜q ≠ val_loc null⌝ := by
  cases t with
  | leaf v =>
    simp only [MTree]
    apply himpl_hexists_l; intro p
    apply himpl_hstar_hpure_l; intro ⟨hq, hp⟩; subst hq
    xsimp [p]
    all_goals first | exact ⟨rfl, hp⟩ | exact ⟨trivial, hp⟩ | exact hp | (intro h; injection h with h; exact absurd h hp) | skip
  | node v l r =>
    simp only [MTree]
    apply himpl_hexists_l; intro p; apply himpl_hexists_l; intro lp; apply himpl_hexists_l; intro rp
    apply himpl_hstar_hpure_l; intro ⟨hq, hp⟩; subst hq
    xsimp [p, lp, rp]
    all_goals first | exact ⟨rfl, hp⟩ | exact ⟨trivial, hp⟩ | exact hp | (intro h; injection h with h; exact absurd h hp) | skip

lemma StackT_null_iff (ts : List STree) (c : val) :
    StackT ts c ==> StackT ts c ∗ ⌜c = val_loc null ↔ ts = []⌝ := by
  cases ts with
  | nil => simp only [StackT]; xsimp; assumption
  | cons t ts =>
    simp only [StackT]
    apply himpl_hexists_l; intro p; apply himpl_hexists_l; intro tp; apply himpl_hexists_l; intro r
    apply himpl_hstar_hpure_l; intro ⟨hc, hp⟩; subst hc
    xsimp [p, tp, r]
    all_goals first | exact ⟨trivial, hp⟩ | exact hp | (intro h; injection h with h; exact absurd h hp) | skip

lemma StackT_push (n : loc) (tp r : val) (t : STree) (ts : List STree) (hn : n ≠ null) :
    n ~~> tp ∗ (n + 1) ~~> r ∗ MTree t tp ∗ StackT ts r ==> StackT (t :: ts) (val_loc n) := by
  simp only [StackT]
  apply himpl_hexists_r _ n; apply himpl_hexists_r _ tp; apply himpl_hexists_r _ r
  apply himpl_hstar_hpure_r _ _ _ ⟨rfl, hn⟩
  xsimp

lemma StackT_nil : emp ==> StackT [] (val_loc null) := by
  simp only [StackT]; xsimp

lemma MTree_leaf_intro (p : loc) (v : val) (hp : p ≠ null) :
    p ~~> v ∗ (p + 1) ~~> val_loc null ∗ (p + 2) ~~> val_loc null ==> MTree (.leaf v) (val_loc p) := by
  simp only [MTree]
  apply himpl_hexists_r _ p
  apply himpl_hstar_hpure_r _ _ _ ⟨rfl, hp⟩
  xsimp

/-- Cells that are no longer tracked (the traversed tree nodes): an opaque `⊤`,
    so that the entailment tactics treat it as an ordinary heap atom. -/
def Junk : hProp := ⊤

lemma junk_intro : emp ==> Junk := himpl_htop_r _

lemma junk_absorb2 (m : loc) {a b : val} : m ~~> a ∗ (m + 1) ~~> b ∗ Junk ==> Junk :=
  himpl_htop_r _

lemma junk_absorb3 (m : loc) {a b c : val} : m ~~> a ∗ (m + 1) ~~> b ∗ (m + 2) ~~> c ∗ Junk ==> Junk :=
  himpl_htop_r _

namespace Lang

-- Sisyphus' `Tree.tree_head`
lang_def tree_head :=
  fun t => !t

lemma tree_head_spec (t : STree) (q : val) :
    { MTree t q }
    [ tree_head q ]
    { v, ⌜v = t.head⌝ ∗ MTree t q } := by
  cases t with
  | leaf v =>
    xwp
    simp only [MTree]
    xpull; intro p ⟨hq, hp⟩; subst hq
    xapp triple_get
    xsimp [p]
    all_goals first | rfl | exact ⟨rfl, hp⟩ | exact ⟨trivial, hp⟩ | skip
  | node v l r =>
    xwp
    simp only [MTree]
    xpull; intro p lp rp ⟨hq, hp⟩; subst hq
    xapp triple_get
    xsimp [p, lp, rp]
    all_goals first | rfl | exact ⟨rfl, hp⟩ | exact ⟨trivial, hp⟩ | skip

-- a fresh leaf
lang_def mk_leaf :=
  fun v =>
    let p := alloc 3 in
    p := v;
    let q := p ++ 1 in
    q := ⟨val_loc null⟩;
    let r := p ++ 2 in
    r := ⟨val_loc null⟩;
    p

lemma mk_leaf_spec (v : val) :
    { emp }
    [ mk_leaf v ]
    { r, MTree (.leaf v) r } := by
  xwp
  have hal := triple_alloc_n 3 (by omega)
  xapp hal
  intro p ⟨hp, hpn⟩; subst hp
  simp only [show ((3 : ℤ)).natAbs = 3 from rfl, make_list, hrange_succ, hrange]
  xstep triple_set
  xstep triple_ptr_add
  xstep triple_set
  xstep triple_ptr_add
  xstep triple_set
  xval
  rw [show ((p : ℤ) + 2).natAbs = p + 2 by omega, show ((p : ℤ) + 1).natAbs = p + 1 by omega]
  xchange (MTree_leaf_intro p v hpn)

-- the function folded over the tree: `fun (i, acc) vl -> (i + 1, vl :: acc)`
lang_def emit :=
  fun cnt acc v =>
    let n0 := !cnt in
    let n1 := n0 + 1 in
    cnt := n1;
    let a := !acc in
    let nd := mk_node v a in
    acc := nd

lemma emit_spec (D : List val) (cnt acc : loc) (v : val) :
    { FoldAcc D cnt acc }
    [ emit cnt acc v ]
    { _, FoldAcc (D ++ [v]) cnt acc } := by
  xwp
  simp only [FoldAcc]
  xpull; intro a
  xapp triple_get
  xstep triple_add
  xstep triple_set
  xstep triple_get
  xstep mk_node_spec
  intro n hn
  xapp triple_set
  obtain ⟨rfl, hn⟩ := hn
  xchange (MList_cons_intro n v x D.reverse hn)
  rw [show v :: D.reverse = (D ++ [v]).reverse by simp]
  xsimp [val_loc n]
  all_goals simp

set_option hsimp.verify false
set_option hsimp.yolo true
set_option maxHeartbeats 0

lang_def tree_to_array :=
  fun t =>
    let head := tree_head t in
    ref cnt := 0 in
    ref acc := ⟨val_loc null⟩ in
    let st0 := mk_node t ⟨val_loc null⟩ in
    ref stk := st0 in
    while (let s := !stk in s != ⟨val_loc null⟩) {
      let s := !stk in
      let tp := !s in
      let sn := s ++ 1 in
      let nx := !sn in
      stk := nx;
      free s;
      free sn;
      let vl := !tp in
      let lpp := tp ++ 1 in
      let lp := !lpp in
      let e := lp = ⟨val_loc null⟩ in
      if e then emit cnt acc vl
      else
        (let rpp := tp ++ 2 in
        let rp := !rpp in
        let n1 := mk_node rp nx in
        let lf := mk_leaf vl in
        let n2 := mk_node lf n1 in
        let n3 := mk_node lp n2 in
        stk := n3)
    };
    let n := !cnt in
    let elts := !acc in
    let m := n + 1 in
    let arr := alloc m in
    arr := n;
    for k in [0:n] {
      val_array_set arr k head
    };
    let idx := n - 1 in
    ref i := idx in
    while (let c := !acc in c != ⟨val_loc null⟩) {
      let c := !acc in
      let el := !c in
      let cn := c ++ 1 in
      let nx := !cn in
      let k := !i in
      val_array_set arr k el;
      let k1 := k - 1 in
      i := k1;
      acc := nx
    };
    arr

lemma tree_to_array_spec (t : STree) (q : val) :
    { MTree t q }
    [ tree_to_array q ]
    { v, ∃ʰ (a : loc), ⌜v = val_loc a⌝ ∗ harray t.toList a ∗ ⊤ } := by
  start_prove_with_nwo
  init_xsimp_time
  start_time!
  xwp
  xapp tree_head_spec
  xref
  xref
  xwp
  xapp mk_node_spec
  intro n0 ⟨hn0e, hn0⟩; subst hn0e
  xref
  -- loop 1 (`tree_fold`): in-order traversal with an explicit stack of pending subtrees
  xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
  xchange StackT_nil
  xchange junk_intro
  xchange (StackT_push n0 q (val_loc null) t [] hn0)
  eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (ts : List STree) => ∃ʰ (D : List val) (st : val),
      ⌜t.toList = D ++ tasksList ts ∧ b = !ts.isEmpty⌝ ∗ p_2 ~~> st ∗ StackT ts st ∗ FoldAcc D p p_1 ∗ Junk)
    (InvImage (· < ·) tasksWeight) <;> try simp only [wp_equiv]
  · exact InvImage.wf _ wellFounded_lt
  · xsimp [(!([t] : List STree).isEmpty), [t], ([] : List val), val_loc n0]
    all_goals try simp only [FoldAcc, MList.eq_1, List.reverse_nil, List.length_nil]
    all_goals try xsimp
    all_goals try simp [tasksList]
  · intro b X
    xwp
    xpull; intro D st ⟨hD, hb⟩
    xchange (StackT_null_iff X st); intro hnull
    xapp triple_get
    xstep triple_neq
    xsimp [D, ?]
    all_goals first | rfl | (cases X <;> simp_all [is_true])
  · intro X
    rcases X with _ | ⟨t', ts'⟩
    · xwp; xpull; intros; simp_all
    simp only [StackT.eq_2]
    xwp
    simp only [hstar_hexists]; xpull
    intro D st hD n tp sr ⟨hst, hn⟩; subst hst
    xapp triple_get
    xstep triple_get
    xstep triple_ptr_add
    xstep triple_get
    xstep triple_set
    rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega]
    xstep triple_free
    xstep triple_free
    cases t' with
    | leaf vv =>
      simp only [MTree.eq_1]
      xwp
      simp only [hstar_hexists]; xpull; intro m ⟨htp, hm⟩; subst htp
      xapp triple_get
      xstep triple_ptr_add
      xstep triple_get
      xstep triple_eq
      xif
      { intro he
        xapp emit_spec
        rw [show ((m : ℤ) + 1).natAbs = m + 1 by omega]
        xchange (junk_absorb3 m)
        xsimp [(!ts'.isEmpty), ts', ?, ?]
        all_goals first
          | (simp only [InvImage, tasksWeight, STree.weight]; omega)
          | (rw [hD]; simp [tasksList, STree.toList]) | simp }
      { intro he; simp [is_true] at he }
    | node vv l r =>
      simp only [MTree.eq_2]
      xwp
      simp only [hstar_hexists]; xpull; intro m lp rp ⟨htp, hm⟩; subst htp
      xchange (MTree_nonnull l lp); intro hlp
      xapp triple_get
      xstep triple_ptr_add
      xstep triple_get
      xstep triple_eq
      xif
      { intro he; exfalso; simp [is_true, hlp] at he }
      { intro he
        xwp
        xapp triple_ptr_add
        xstep triple_get
        rw [show ((m : ℤ) + 1).natAbs = m + 1 by omega, show ((m : ℤ) + 2).natAbs = m + 2 by omega]
        xwp
        xchange (junk_absorb3 m)
        xapp mk_node_spec
        intro n1 hn1; obtain ⟨rfl, hn1⟩ := hn1
        xwp
        xchange (StackT_push n1 _ _ r ts' hn1)
        xapp mk_leaf_spec
        xwp
        xapp mk_node_spec
        intro n2 hn2; obtain ⟨rfl, hn2⟩ := hn2
        xwp
        xchange (StackT_push n2 _ (val_loc n1) _ (r :: ts') hn2)
        xapp mk_node_spec
        intro n3 hn3; obtain ⟨rfl, hn3⟩ := hn3
        xwp
        xchange (StackT_push n3 _ (val_loc n2) l _ hn3)
        xapp triple_set
        xsimp [true, ?, D, val_loc n3]
        all_goals first
          | (simp only [InvImage, tasksWeight, STree.weight]; omega)
          | (rw [hD]; simp [tasksList, STree.toList]) | rfl | simp }
  · intro w; try dsimp only
    xpull; intro ts D st ⟨hD, hb0⟩
    obtain rfl : ts = [] := by cases ts; rfl; simp at hb0
    simp only [tasksList, List.append_nil] at hD
    simp only [FoldAcc, StackT.eq_1]
    xpull; intro el0
    xwp
    xapp triple_get
    xstep triple_get
    xstep triple_add
    have hal := triple_alloc_n ((t.toList.length : ℤ) + 1) (by omega)
    xstep hal
    intro a ⟨ha, hanull⟩; subst ha
    rw [show ((t.toList.length : ℤ) + 1).natAbs = t.toList.length + 1 by omega]
    simp only [make_list, hrange_succ]
    xstep triple_set
    rw [← wp_equiv, make_list_eq_replicate]
    xchange (harray_of_cells_replicate t.toList.length val_uninit a)
    rw [show List.replicate t.toList.length val_uninit =
      List.replicate (0 : ℤ).toNat t.head ++ List.replicate (t.toList.length - (0 : ℤ).toNat) val_uninit by simp]
    -- `Array.make len head` (the invariant carries the whole heap: no frame around the loop)
    xfor (fun k => harray (List.replicate k.toNat t.head ++
        List.replicate (t.toList.length - k.toNat) val_uninit) a ∗
      (p_2 ~~> val_loc null ∗ p ~~> val_int t.toList.length ∗ p_1 ~~> x ∗ MList t.toList.reverse x ∗ Junk))
    { intro k h1 h2
      have hs := triple_array_set
        (List.replicate k.toNat t.head ++ List.replicate (t.toList.length - k.toNat) val_uninit) a k t.head
        (by simp; omega)
      rw [← set_replicate_fill t.head val_uninit t.toList.length k h1 (by omega)]
      exact triple_frame _ _ _ _ hs }
    { intro v2; try dsimp only
      rw [show ((t.toList.length : ℤ)).toNat = t.toList.length by omega, Nat.sub_self, List.replicate_zero,
        List.append_nil]
      xstep triple_sub
      xref
      rw [show List.replicate t.toList.length t.head =
        List.replicate (t.toList.length - ([] : List val).length) t.head ++ ([] : List val).reverse by simp]
      -- loop 2 (`List.fold_left` over `elts`, walking `acc`): fill the array from the end
      xwp; xseq_xlet_if_needed_xwp; xstruct_if_needed
      eapply xwhile_inv_basic_lemmaQ (fun (b : Bool) (X : List val) => ∃ʰ (pre : List val) (c : val),
          ⌜t.toList.reverse = pre ++ X ∧ b = !X.isEmpty⌝ ∗
          p_3 ~~> val_int ((t.toList.length : ℤ) - 1 - pre.length) ∗ p_1 ~~> c ∗ MList X c ∗
          harray (List.replicate (t.toList.length - pre.length) t.head ++ pre.reverse) a ∗
          p_2 ~~> val_loc null ∗ p ~~> val_int t.toList.length ∗ Junk)
        (InvImage (· < ·) List.length) <;> try simp only [wp_equiv]
      · exact InvImage.wf _ wellFounded_lt
      · xsimp [(!t.toList.reverse.isEmpty), t.toList.reverse, ([] : List val), x]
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
        have hl2 : t.toList.length = pre.length + X'.length + 1 := by
          have := congrArg List.length hL; simp at this; omega
        have hs := fun i v (h : 0 ≤ i ∧ i < _) => triple_array_set
          (List.replicate (t.toList.length - pre.length) t.head ++ pre.reverse) a i v h
        simp only [MList.eq_2, hstar_hexists]
        xpull; intro q' r' ⟨hc, hq'⟩; subst hc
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
          show ((t.toList.length : ℤ) - 1 - pre.length).natAbs = (t.toList.length - pre.length) - 1 by omega,
          set_replicate_append t.head x_1 (t.toList.length - pre.length) pre.reverse (by omega)]
        xchange (junk_absorb2 q')
        rw [show t.toList.length - pre.length - 1 = t.toList.length - (pre ++ [x_1]).length by simp; omega,
          show x_1 :: pre.reverse = (pre ++ [x_1]).reverse by simp,
          show (t.toList.length : ℤ) - 1 - pre.length - 1 =
            (t.toList.length : ℤ) - 1 - ((pre ++ [x_1]).length : ℕ) by simp; omega]
        xsimp [(!X'.isEmpty), X', pre ++ [x_1], x_2]
        all_goals first | (show X'.length < (x_1 :: X').length; simp) | (rw [hL]; simp) | simp
      · intro w2; try dsimp only
        xpull; intro X pre c ⟨hL, hb⟩
        obtain rfl : X = [] := by cases X; rfl; simp at hb
        simp only [List.append_nil] at hL
        have hpre : pre.length = t.toList.length := by rw [← hL]; simp
        rw [show t.toList.length - pre.length = 0 by omega, List.replicate_zero, List.nil_append, ← hL,
          List.reverse_reverse]
        simp only [MList.eq_1]; xpull
        xval
        xsimp [a] }
  get_xsimp_time
  end_time!

end Lang
