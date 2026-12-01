import SPLean.Experiments.Sisyphus.Common

/-! Heap-allocated singly linked lists for the Sisyphus ports.
    A node is two consecutive cells `p ~~> x ∗ (p+1) ~~> next` (allocated with
    `alloc 2`); the empty list is `null`. -/

open Theories prim val trm

set_option hsimp.verify true

lemma triple_alloc2 :
    triple (trm_app val_alloc (val_int 2))
      emp
      (fun r ↦ ∃ʰ p, ⌜r = val_loc p⌝ ∗ ⌜p ≠ null⌝ ∗ p ~~> val_uninit ∗ (p + 1) ~~> val_uninit) := by
  move=> s hs
  apply eval.eval_alloc_prim => // p sb hsb hp hdj
  have hs' : s = ∅ := hs
  subst hs'
  simp only [Finmap.union_empty]
  apply hexists_intro _ p
  rw [hstar_hpure_l]; refine ⟨rfl, ?_⟩
  rw [hstar_hpure_l]; refine ⟨hp, ?_⟩
  subst hsb
  simp [conseq, make_list]
  refine hstar_intro _ _ _ _ (hsingle_intro _ _) (hsingle_intro _ _) ?_
  apply Finmap.Disjoint.symm
  apply disjoint_single
  simp

/-- `MList L q`: `q` points to a null-terminated list with contents `L`. -/
def MList : List val → val → hProp
  | [], q => ⌜q = val_loc null⌝
  | x :: L, q => ∃ʰ (p : loc) (r : val), ⌜q = val_loc p ∧ p ≠ null⌝ ∗ p ~~> x ∗ (p + 1) ~~> r ∗ MList L r

/-- `MLSeg L q q'`: a list segment with contents `L` from `q` to `q'`. -/
def MLSeg : List val → val → val → hProp
  | [], q, q' => ⌜q = q'⌝
  | x :: L, q, q' => ∃ʰ (p : loc) (r : val), ⌜q = val_loc p ∧ p ≠ null⌝ ∗ p ~~> x ∗ (p + 1) ~~> r ∗ MLSeg L r q'

lemma MList_nil (q : val) : MList [] q = ⌜q = val_loc null⌝ := rfl
lemma MLSeg_nil (q q' : val) : MLSeg [] q q' = ⌜q = q'⌝ := rfl

lemma MLSeg_snoc (L : List val) (q : val) (p : loc) (x r : val) (hp : p ≠ null) :
    MLSeg L q (val_loc p) ∗ p ~~> x ∗ (p + 1) ~~> r ==> MLSeg (L ++ [x]) q r := by
  induction L generalizing q with
  | nil =>
    simp only [MLSeg, List.nil_append]
    apply himpl_hstar_hpure_l; intro hq; subst hq
    apply himpl_hexists_r _ p; apply himpl_hexists_r _ r
    apply himpl_hstar_hpure_r _ _ _ ⟨rfl, hp⟩
    xsimp
  | cons y L ih =>
    simp only [MLSeg, List.cons_append]
    rw [hstar_hexists]; apply himpl_hexists_l; intro p'
    rw [hstar_hexists]; apply himpl_hexists_l; intro r'
    apply himpl_hexists_r _ p'; apply himpl_hexists_r _ r'
    rw [hstar_assoc]; apply himpl_hstar_hpure_l; intro hpq
    apply himpl_hstar_hpure_r _ _ _ hpq
    rw [hstar_assoc, hstar_assoc]
    apply himpl_frame_r; apply himpl_frame_r
    exact ih r'

lemma MLSeg_MList (L R : List val) (q c : val) :
    MLSeg L q c ∗ MList R c ==> MList (L ++ R) q := by
  induction L generalizing q with
  | nil =>
    simp only [MLSeg, List.nil_append]
    apply himpl_hstar_hpure_l; intro hq; subst hq; xsimp
  | cons y L ih =>
    simp only [MLSeg, MList, List.cons_append]
    rw [hstar_hexists]; apply himpl_hexists_l; intro p'
    rw [hstar_hexists]; apply himpl_hexists_l; intro r'
    apply himpl_hexists_r _ p'; apply himpl_hexists_r _ r'
    rw [hstar_assoc]; apply himpl_hstar_hpure_l; intro hpq
    apply himpl_hstar_hpure_r _ _ _ hpq
    rw [hstar_assoc, hstar_assoc]
    apply himpl_frame_r; apply himpl_frame_r
    exact ih r'

lemma MList_null_iff (L : List val) (c : val) :
    MList L c ==> MList L c ∗ ⌜c = val_loc null ↔ L = []⌝ := by
  cases L with
  | nil => simp only [MList]; xsimp; assumption
  | cons x L =>
    simp only [MList]
    apply himpl_hexists_l; intro p; apply himpl_hexists_l; intro r
    apply himpl_hstar_hpure_l; intro ⟨hc, hp⟩; subst hc
    xsimp [p, r]
    all_goals first | exact ⟨trivial, hp⟩ | exact hp | (intro h; injection h with h; exact absurd h hp) | skip

lemma MList_cons_intro (n : loc) (x r : val) (L : List val) (hn : n ≠ null) :
    n ~~> x ∗ (n + 1) ~~> r ∗ MList L r ==> MList (x :: L) (val_loc n) := by
  simp only [MList]
  apply himpl_hexists_r _ n; apply himpl_hexists_r _ r
  apply himpl_hstar_hpure_r _ _ _ ⟨rfl, hn⟩
  xsimp

lemma MLSeg_single (n : loc) (x r : val) (hn : n ≠ null) :
    n ~~> x ∗ (n + 1) ~~> r ==> MLSeg [x] (val_loc n) r := by
  simp only [MLSeg]
  apply himpl_hexists_r _ n; apply himpl_hexists_r _ r
  apply himpl_hstar_hpure_r _ _ _ ⟨rfl, hn⟩
  xsimp

lemma MLSeg_null (L : List val) (q : val) : MLSeg L q (val_loc null) ==> MList L q := by
  have h := MLSeg_MList L [] q (val_loc null)
  simp only [List.append_nil] at h
  apply himpl_trans _ _ _ _ h
  simp only [MList]; xsimp

/-- A FIFO queue with contents `Q`: `f` points to the first node, `b` to the last one
    (whose `next` is null). -/
def QueueRep : List val → val → val → hProp
  | [], f, _ => ⌜f = val_loc null⌝
  | y :: Q, f, b => ∃ʰ (Q' : List val) (x : val) (bl : loc),
      ⌜y :: Q = Q' ++ [x] ∧ b = val_loc bl ∧ bl ≠ null⌝ ∗
      MLSeg Q' f (val_loc bl) ∗ bl ~~> x ∗ (bl + 1) ~~> val_loc null

lemma QueueRep_nil_null (Q : List val) (f b : val) :
    QueueRep Q f b ==> QueueRep Q f b ∗ ⌜f = val_loc null ↔ Q = []⌝ := by
  cases Q with
  | nil => simp only [QueueRep]; xsimp; assumption
  | cons y Q =>
    simp only [QueueRep]
    apply himpl_hexists_l; intro Q'; apply himpl_hexists_l; intro x; apply himpl_hexists_l; intro bl
    apply himpl_hstar_hpure_l; intro ⟨hQ, hb, hbl⟩
    cases Q' with
    | nil =>
      simp only [MLSeg]; xpull
      xsimp [([] : List val), x, bl]
      all_goals first | exact ⟨hQ, hb, hbl⟩ | (intro h; injection h with h; exact absurd h hbl) |
        (simp only [MLSeg]; xsimp) | simp_all
    | cons z Q'' =>
      simp only [MLSeg]
      xpull; intro p r ⟨hf, hp⟩; subst hf
      xsimp [z :: Q'', x, bl, p, r]
      all_goals first | exact ⟨hQ, hb, hbl⟩ | (intro h; injection h with h; exact absurd h hp) |
        (simp only [MLSeg]; xsimp [p, r]; try exact ⟨trivial, hp⟩) | simp_all

/-- Enqueue a fresh node `c` (with `next = null`) into an empty queue. -/
lemma QueueRep_enq_empty (c : loc) (x : val) (hc : c ≠ null) :
    c ~~> x ∗ (c + 1) ~~> val_loc null ==> QueueRep [x] (val_loc c) (val_loc c) := by
  simp only [QueueRep]
  apply himpl_hexists_r _ []; apply himpl_hexists_r _ x; apply himpl_hexists_r _ c
  apply himpl_hstar_hpure_r _ _ _ ⟨rfl, rfl, hc⟩
  simp only [MLSeg]; xsimp

/-- Enqueue `c` after the last node `bl`: the program has set `bl.next := c`. -/
lemma QueueRep_enq (Q' : List val) (y : val) (f : val) (bl c : loc) (x : val)
    (hbl : bl ≠ null) (hc : c ≠ null) :
    MLSeg Q' f (val_loc bl) ∗ bl ~~> y ∗ (bl + 1) ~~> val_loc c ∗ c ~~> x ∗ (c + 1) ~~> val_loc null ==>
      QueueRep (Q' ++ [y] ++ [x]) f (val_loc c) := by
  rw [show Q' ++ [y] ++ [x] = (Q'.head? |>.getD y) :: ((Q' ++ [y] ++ [x]).tail) by
        cases Q' <;> simp]
  simp only [QueueRep]
  apply himpl_hexists_r _ (Q' ++ [y]); apply himpl_hexists_r _ x; apply himpl_hexists_r _ c
  apply himpl_hstar_hpure_r _ _ _ ⟨by cases Q' <;> simp, rfl, hc⟩
  xchange (MLSeg_snoc Q' f bl y (val_loc c) hbl)
  xsimp

/-- A complete queue is a null-terminated list. -/
lemma QueueRep_MList (Q : List val) (f b : val) : QueueRep Q f b ==> MList Q f := by
  cases Q with
  | nil => simp only [QueueRep, MList]; xsimp
  | cons y Q =>
    simp only [QueueRep]
    apply himpl_hexists_l; intro Q'; apply himpl_hexists_l; intro x; apply himpl_hexists_l; intro bl
    apply himpl_hstar_hpure_l; intro ⟨hQ, hb, hbl⟩
    rw [hQ]
    xchange (MLSeg_snoc Q' f bl x (val_loc null) hbl)
    xchange (MLSeg_null (Q' ++ [x]) f)

namespace Lang

lang_def mk_node :=
  fun x nxt =>
    let p := alloc 2 in
    p := x;
    let q := p ++ 1 in
    q := nxt;
    p

lemma mk_node_spec (x nxt : val) :
    { emp }
    [ mk_node x nxt ]
    { v, ∃ʰ p, ⌜v = val_loc p ∧ p ≠ null⌝ ∗ p ~~> x ∗ (p + 1) ~~> nxt } := by
  xwp
  xapp triple_alloc2
  intro p hp
  xstep triple_set
  xstep triple_ptr_add
  xstep triple_set
  xval
  xsimp [p]
  all_goals first | exact ⟨rfl, hp⟩ | omega | (simp; omega) | skip

end Lang
