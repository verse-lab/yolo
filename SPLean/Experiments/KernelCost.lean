import SPLean.Extra.Yolo.FastReplay

/-! Kernel-cost experiment: how should a proof of `sep L ==> sep R` (`R` a permutation
of `L`, both literal lists of atoms) be shaped so that the kernel checks it fast?

Tactics (each builds the whole proof term directly and assigns the goal; the kernel
checks it when the declaration is added):
* `kc_split`   (A)  one `kc_step` per atom, right side split as `C ++ h :: D`;
* `kc_aligned` (A₀) like A, but cancels the heads of both sides (needs equal order);
* `kc_let`     (B)  like A₀, with every list suffix `let`-bound once (linear term);
* `kc_refl`    (C)  reflection: atoms ↦ indices, `List.isPerm` decided by the kernel. -/

open Lean Meta Elab Tactic

namespace KernelCost

theorem kc_step (A B C D : List hProp) (h : hProp) :
    sep (A ++ B) ==> sep (C ++ D) → sep (A ++ h :: B) ==> sep (C ++ h :: D) := by
  intro H; rw [sep_append_cons, sep_append_cons]; exact himpl_frame_r _ _ _ H

theorem kc_base : sep ([] : List hProp) ==> sep [] := himpl_refl _

theorem kc_sep_perm (f : Nat → hProp) : ∀ {L R : List Nat}, L.Perm R →
    sep (L.map f) = sep (R.map f) := by
  intro L R p
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, sep_unfold, ih]
  | swap x y l => simp only [List.map_cons, sep_unfold]; exact hstar_comm_assoc _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem kc_refl_cancel (f : Nat → hProp) (L R : List Nat) (h : L.isPerm R = true) :
    sep (L.map f) ==> sep (R.map f) :=
  himpl_of_eq _ _ (kc_sep_perm f (List.isPerm_iff.mp h))

/-- Read `sep [a₁, …, aₙ] ==> sep [b₁, …, bₙ]` off the main goal. -/
def goalLists : TacticM (Array Expr × Array Expr) := do
  let t ← instantiateMVars (← getMainTarget)
  let_expr himpl l r := t.consumeMData | throwError "not an entailment"
  let_expr sep ll := l | throwError "lhs not sep"
  let_expr sep rl := r | throwError "rhs not sep"
  let some ls := ll.listLit? | throwError "lhs not a literal list"
  let some rs := rl.listLit? | throwError "rhs not a literal list"
  return (ls.2.toArray, rs.2.toArray)

def hPropTy : Expr := mkConst ``hProp
def lit (xs : List Expr) : Expr := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) hPropTy x acc)
  (mkApp (mkConst ``List.nil [0]) hPropTy)

/-- (A) cancel the head of the left side against its position `j` on the right. -/
partial def splitProof (ls rs : List Expr) : Expr :=
  match ls with
  | [] => mkConst ``kc_base
  | h :: B =>
    let j := (rs.findIdx? (· == h)).getD 0
    let C := rs.take j; let D := rs.drop (j + 1)
    mkAppN (mkConst ``kc_step) #[lit [], lit B, lit C, lit D, h, splitProof B (C ++ D)]

elab "kc_split" : tactic => do
  let (ls, rs) ← goalLists
  (← getMainGoal).assign (splitProof ls.toList rs.toList)

/-- (A₀) both sides in the same order: always cancel the heads (`A = C = []`). -/
def alignedProof (ls : List Expr) : Expr :=
  (ls.length.fold (init := (mkConst ``kc_base, ([] : List Expr))) fun k _ (pf, B) =>
    let h := ls[ls.length - 1 - k]!
    (mkAppN (mkConst ``kc_step) #[lit [], lit B, lit [], lit B, h, pf], h :: B)).1

elab "kc_aligned" : tactic => do
  let (ls, _) ← goalLists
  (← getMainGoal).assign (alignedProof ls.toList)

/-- (B) like (A₀), but each suffix `sᵢ := hᵢ :: sᵢ₊₁` is `let`-bound once, so the
    term has linear size (every list is referred to by its variable). -/
partial def withSuffixes (ls : Array Expr) (i : Nat) (next : Expr) (acc : Array Expr)
    (k : Array Expr → MetaM Expr) : MetaM Expr := do
  if i == 0 then k acc else
  let v := mkApp3 (mkConst ``List.cons [0]) hPropTy ls[i - 1]! next
  withLetDecl (.mkSimple s!"s{i - 1}") (mkApp (mkConst ``List [0]) hPropTy) v fun s =>
    withSuffixes ls (i - 1) s (acc.push s) k

def letProof (ls : Array Expr) : MetaM Expr := do
  let n := ls.size
  withLetDecl `sn (mkApp (mkConst ``List [0]) hPropTy) (lit []) fun sn =>
    withSuffixes ls n sn #[sn] fun acc => do      -- acc = [sₙ, sₙ₋₁, …, s₀]
      let suf (i : Nat) := acc[n - i]!
      let mut pf := mkConst ``kc_base
      for k in [0:n] do
        let i := n - 1 - k
        pf := mkAppN (mkConst ``kc_step) #[lit [], suf (i + 1), lit [], suf (i + 1), ls[i]!, pf]
      mkLetFVars acc pf

elab "kc_let" : tactic => do
  let (ls, _) ← goalLists
  (← getMainGoal).assign (← letProof ls)

/-- (C) reflection: atoms ↦ indices into `env`, permutation decided by the kernel. -/
elab "kc_refl" : tactic => do
  let (ls, rs) ← goalLists
  let env := lit ls.toList
  let idx (x : Expr) : Nat := (ls.findIdx? (· == x)).getD 0
  let natLit (xs : List Nat) : Expr := xs.foldr (fun i acc =>
    mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit i) acc) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
  let f ← withLocalDeclD `i (mkConst ``Nat) fun i =>
    mkLambdaFVars #[i] (mkApp4 (mkConst ``List.getD [0]) hPropTy env i (mkConst ``hempty))
  let L := natLit (List.range ls.size); let R := natLit (rs.toList.map idx)
  let pf := mkAppN (mkConst ``kc_refl_cancel) #[f, L, R,
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)]
  (← getMainGoal).assign pf

/-! ### (D) Balanced trees: cancelling an atom rebuilds only one root-to-atom path. -/

inductive HTree where
  | leaf
  | node (l : HTree) (x : hProp) (r : HTree)

def sepT : HTree → hProp
  | .leaf => emp
  | .node l x r => sepT l ∗ x ∗ sepT r

def flatten : HTree → List hProp
  | .leaf => []
  | .node l x r => flatten l ++ x :: flatten r

/-- Atom at a path (`false` = left, `true` = right, `[]` = this node); `emp` off the tree. -/
def getAt : HTree → List Bool → hProp
  | .leaf, _ => emp
  | .node _ x _, [] => x
  | .node l _ _, false :: p => getAt l p
  | .node _ _ r, true :: p => getAt r p

def setAt : HTree → List Bool → hProp → HTree
  | .leaf, _, _ => .leaf
  | .node l _ r, [], y => .node l y r
  | .node l x r, false :: p, y => .node (setAt l p y) x r
  | .node l x r, true :: p, y => .node l x (setAt r p y)

theorem sep_flatten : ∀ T, sep (flatten T) = sepT T
  | .leaf => rfl
  | .node l x r => by
    simp only [flatten, sepT, ← unpack_sep'', sep_unfold, sep_flatten l, sep_flatten r]

theorem sepT_split : ∀ T p, sepT T = getAt T p ∗ sepT (setAt T p emp)
  | .leaf, _ => by simp only [getAt, setAt, sepT, hstar_hempty_l]
  | .node l x r, [] => by simp only [getAt, setAt, sepT, hstar_hempty_l]; exact hstar_comm_assoc _ _ _
  | .node l x r, false :: p => by
    simp only [getAt, setAt, sepT]; rw [sepT_split l p, hstar_assoc]
  | .node l x r, true :: p => by
    simp only [getAt, setAt, sepT]; rw [sepT_split r p]
    rw [hstar_comm_assoc x, hstar_comm_assoc (sepT l)]

theorem kc_tstep (L R : HTree) (p q : List Bool)
    (H : sepT (setAt L p emp) ==> sepT (setAt R q emp)) (he : getAt L p = getAt R q) :
    sepT L ==> sepT R := by
  rw [sepT_split L p, sepT_split R q, he]; exact himpl_frame_r _ _ _ H

theorem kc_tintro (l r : List hProp) (TL TR : HTree) (hl : flatten TL = l) (hr : flatten TR = r)
    (H : sepT TL ==> sepT TR) : sep l ==> sep r := by
  subst hl hr; rw [sep_flatten, sep_flatten]; exact H

def mkNode (l x r : Expr) : Expr := mkApp3 (mkConst ``HTree.node) l x r
def mkLeaf : Expr := mkConst ``HTree.leaf
def mkPath (p : List Bool) : Expr :=
  p.foldr (fun b acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Bool)
    (mkConst (if b then ``Bool.true else ``Bool.false)) acc) (mkApp (mkConst ``List.nil [0]) (mkConst ``Bool))

/-- A balanced tree over `xs`, as an `Expr` mirror plus each atom's path. -/
inductive T where | leaf | node (l : T) (x : Expr) (r : T)
  deriving Inhabited

partial def build (xs : Array Expr) (lo hi : Nat) : T :=
  if lo ≥ hi then .leaf else
  let m := (lo + hi) / 2
  .node (build xs lo m) xs[m]! (build xs (m + 1) hi)

partial def T.toExpr : T → Expr
  | .leaf => mkLeaf
  | .node l x r => mkNode l.toExpr x r.toExpr

partial def T.paths (t : T) (pre : List Bool := []) (acc : Std.HashMap Expr (List Bool) := ∅) :
    Std.HashMap Expr (List Bool) :=
  match t with
  | .leaf => acc
  | .node l x r => r.paths (pre ++ [true]) (l.paths (pre ++ [false]) (acc.insert x pre))

/-- Replace the atom at path `p` by `emp`, sharing every subtree off the path. Works on
    `(T, Expr)` pairs so that unchanged subtrees keep their `Expr` pointers. -/
inductive TE where | leaf | node (l : TE) (x : Expr) (r : TE) (e : Expr)
  deriving Inhabited
def TE.expr : TE → Expr | .leaf => mkLeaf | .node _ _ _ e => e
partial def T.toTE : T → TE
  | .leaf => .leaf
  | .node l x r => let l' := l.toTE; let r' := r.toTE; .node l' x r' (mkNode l'.expr x r'.expr)
partial def TE.erase : TE → List Bool → TE
  | .leaf, _ => .leaf
  | .node l _ r _, [] => .node l (mkConst ``hempty) r (mkNode l.expr (mkConst ``hempty) r.expr)
  | .node l x r _, false :: p => let l' := l.erase p; .node l' x r (mkNode l'.expr x r.expr)
  | .node l x r _, true :: p => let r' := r.erase p; .node l x r' (mkNode l.expr x r'.expr)

elab "kc_tree" : tactic => do
  let (ls, rs) ← goalLists
  let tl := build ls 0 ls.size; let tr := build rs 0 rs.size
  let pl := tl.paths; let pr := tr.paths
  -- states before each step: trees with atoms ls[0..k) already replaced by `emp`
  let mut L := tl.toTE; let mut R := tr.toTE
  let mut steps : Array (Expr × Expr × List Bool × List Bool × Expr) := #[]
  for x in ls do
    let p := pl.getD x []; let q := pr.getD x []
    steps := steps.push (L.expr, R.expr, p, q, x)
    L := L.erase p; R := R.erase q
  let hPropTy := mkConst ``hProp
  let mut pf := mkApp (mkConst ``himpl_refl) (mkApp (mkConst ``sepT) L.expr)
  for (Lk, Rk, p, q, x) in steps.reverse do
    pf := mkAppN (mkConst ``kc_tstep) #[Lk, Rk, mkPath p, mkPath q, pf,
      mkApp2 (mkConst ``Eq.refl [1]) hPropTy x]
  let lst (xs : Array Expr) := lit xs.toList
  let refl (e : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) hPropTy) e
  pf := mkAppN (mkConst ``kc_tintro) #[lst ls, lst rs, tl.toExpr, tr.toExpr, refl (lst ls), refl (lst rs), pf]
  (← getMainGoal).assign pf

end KernelCost
