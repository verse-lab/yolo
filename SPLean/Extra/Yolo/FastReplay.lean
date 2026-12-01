import SPLean.Extra.Yolo.Reconstruction

/-!
# Yolo: fast replay of cancellation steps

The original reconstruction lemmas address list items by index and require two
normalisation steps after each application (see `my_simp`):

* proving `l[i]? = l'[j]?` by `rfl`, and
* rewriting `l.eraseIdx i` back into a literal list with
  `simp only [List.eraseIdx, List.append]`, which produces an `Eq.mpr`
  proof chain whose size grows with the list (and is re-checked by the kernel).

Here we use *split* lemma forms instead: the list is given as `A ++ h :: B` with
`A`, `B` explicit literal lists computed at the meta level, and the new goal is
created directly with the literal list `A ++ B` (no rewriting). The goal and the
lemma's conclusion agree up to unfolding `List.append` on literal lists, which we
do not check in the elaborator: the kernel checks it when the declaration is
added (it is cheap there and needs no proof term).
-/

open Lean Meta Elab Tactic

/-! ## Split-form lemmas -/

theorem sep_append_cons (A B : List hProp) (h : hProp) :
    sep (A ++ h :: B) = h ∗ sep (A ++ B) := by
  rw [← unpack_sep'', ← unpack_sep'', sep_unfold]
  rw [hstar_comm_assoc]

theorem cancel_r_split (A B l : List hProp) (h hra hrg : hProp) :
    sep (A ++ B) ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep l →
    sep (A ++ h :: B) ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep (h :: l) := by
  intro H
  rw [sep_append_cons, sep_unfold, hstar_assoc, hstar_comm_assoc hrg h, hstar_comm_assoc hra h]
  exact himpl_frame_r _ _ _ H

/-- Same as `cancel_r_split`, stated with `List.append` instead of `++`, so the
    kernel does not have to unfold the `HAppend`/`Append` instances when checking
    `List.append A (h :: B) ≡ [literal]` (lemma-form experiment). -/
theorem cancel_r_split_app (A B l : List hProp) (h hra hrg : hProp) :
    sep (List.append A B) ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep l →
    sep (List.append A (h :: B)) ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep (h :: l) :=
  cancel_r_split A B l h hra hrg

/-- Split form of `cancel_same_hsingle_right`: cancel `p ~~> v₁` on the left
    against `p ~~> v₂` on the right, leaving `v₁ = v₂`. -/
theorem cancel_hsingle_split (A B l : List hProp) (p : loc) (v1 v2 : val)
    (hlw hlt hra hrg : hProp) :
    sep (A ++ B) ∗ hlw ∗ hlt ==> hra ∗ hrg ∗ sep l → v1 = v2 →
    sep (A ++ (p ~~> v1) :: B) ∗ hlw ∗ hlt ==> hra ∗ hrg ∗ sep ((p ~~> v2) :: l) := by
  intro H heq; subst heq
  rw [sep_append_cons, sep_unfold, hstar_assoc, hstar_comm_assoc hrg (p ~~> v1),
    hstar_comm_assoc hra (p ~~> v1)]
  exact himpl_frame_r _ _ _ H

/-! ## Balanced-tree form of the left-hand accumulator (`hsimp.prLemma = 3`)

Cancelling the atom at position `j` of a literal list rebuilds the list up to `j`,
which the kernel then compares element by element: quadratic over a run of
cancellations. Keeping the accumulator as a balanced tree whose cancelled nodes are
marked `none` rebuilds only one root-to-node path per step, sharing all other
subtrees, so each step costs the kernel logarithmic time. -/

inductive OTree where
  | leaf
  | node (l : OTree) (x : Option hProp) (r : OTree)

def sepO : OTree → hProp
  | .leaf => emp
  | .node l (some x) r => sepO l ∗ x ∗ sepO r
  | .node l none r => sepO l ∗ sepO r

def flatO : OTree → List hProp
  | .leaf => []
  | .node l (some x) r => flatO l ++ x :: flatO r
  | .node l none r => flatO l ++ flatO r

/-- Atom at a path (`false` = left, `true` = right, `[]` = this node), `emp` if none. -/
def getO : OTree → List Bool → hProp
  | .leaf, _ => emp
  | .node _ (some x) _, [] => x
  | .node _ none _, [] => emp
  | .node l _ _, false :: p => getO l p
  | .node _ _ r, true :: p => getO r p

/-- Mark the node at a path as cancelled. -/
def delO : OTree → List Bool → OTree
  | .leaf, _ => .leaf
  | .node l _ r, [] => .node l none r
  | .node l x r, false :: p => .node (delO l p) x r
  | .node l x r, true :: p => .node l x (delO r p)

theorem sep_flatO : ∀ T, sep (flatO T) = sepO T
  | .leaf => rfl
  | .node l (some x) r => by
    simp only [flatO, sepO, ← unpack_sep'', sep_unfold, sep_flatO l, sep_flatO r]
  | .node l none r => by
    simp only [flatO, sepO, ← unpack_sep'', sep_flatO l, sep_flatO r]

theorem sepO_split : ∀ T p, sepO T = getO T p ∗ sepO (delO T p)
  | .leaf, _ => by simp only [getO, delO, sepO, hstar_hempty_l]
  | .node l (some x) r, [] => by simp only [getO, delO, sepO]; exact hstar_comm_assoc _ _ _
  | .node l none r, [] => by simp only [getO, delO, sepO, hstar_hempty_l]
  | .node l (some x) r, false :: p => by
    simp only [getO, delO, sepO]; rw [sepO_split l p, hstar_assoc]
  | .node l none r, false :: p => by
    simp only [getO, delO, sepO]; rw [sepO_split l p, hstar_assoc]
  | .node l (some x) r, true :: p => by
    simp only [getO, delO, sepO]; rw [sepO_split r p, hstar_comm_assoc x, hstar_comm_assoc (sepO l)]
  | .node l none r, true :: p => by
    simp only [getO, delO, sepO]; rw [sepO_split r p, hstar_comm_assoc (sepO l)]

theorem tree_intro (la : List hProp) (T : OTree) (W R : hProp) (h : flatO T = la)
    (H : sepO T ∗ W ==> R) : sep la ∗ W ==> R := by
  subst h; rw [sep_flatO]; exact H

theorem tree_elim (T : OTree) (la : List hProp) (W R : hProp) (h : flatO T = la)
    (H : sep la ∗ W ==> R) : sepO T ∗ W ==> R := by
  subst h; rw [← sep_flatO]; exact H

theorem cancel_r_tree (T : OTree) (p : List Bool) (h hra hrg : hProp) (l : List hProp)
    (he : getO T p = h) :
    sepO (delO T p) ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep l →
    sepO T ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep (h :: l) := by
  intro H
  rw [sepO_split T p, he, sep_unfold, hstar_assoc, hstar_comm_assoc hrg h, hstar_comm_assoc hra h]
  exact himpl_frame_r _ _ _ H

theorem cancel_hsingle_tree (T : OTree) (q : List Bool) (p : loc) (v1 v2 : val)
    (hlw hlt hra hrg : hProp) (l : List hProp) (he : getO T q = (p ~~> v1)) :
    sepO (delO T q) ∗ hlw ∗ hlt ==> hra ∗ hrg ∗ sep l → v1 = v2 →
    sepO T ∗ hlw ∗ hlt ==> hra ∗ hrg ∗ sep ((p ~~> v2) :: l) := by
  intro H heq; subst heq
  rw [sepO_split T q, he, sep_unfold, hstar_assoc, hstar_comm_assoc hrg (p ~~> v1),
    hstar_comm_assoc hra (p ~~> v1)]
  exact himpl_frame_r _ _ _ H

/-! ## Meta-level helpers -/

/-- Read a list `[x₁, …, xₙ]` (up to `whnfR`, so `List.append` of literals is fine). -/
partial def listLit? (e : Expr) : MetaM (Option (Array Expr)) := go e #[]
where
  go (e : Expr) (acc : Array Expr) : MetaM (Option (Array Expr)) := do
    let e ← whnfR e
    match_expr e with
    | List.nil _ => return some acc
    | List.cons _ x xs => go xs (acc.push x)
    | _ =>
      -- `List.append`/`++` of literals is not reducible-transparent: unfold it
      let e' ← whnfD e
      if e'.isAppOfArity ``List.nil 1 || e'.isAppOfArity ``List.cons 3 then go e' acc
      else return none

def mkListLit (xs : Array Expr) (tail : Expr := mkApp (mkConst ``List.nil [0]) (mkConst ``hProp)) :
    Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``hProp) x acc) tail

/-- `sep L ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep (h :: l)` with `L[j] ≡ h`:
    cancel `h`, leaving `sep (L without index j) ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep l`. -/
elab "yolo_cancel_r " j:num : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  -- t = himpl (sep L ∗ rest) (hra ∗ (hrg ∗ sep R))
  let_expr himpl lhs rhs := t | throwError "yolo_cancel_r: not an entailment"
  let_expr HStar.hStar _ _ _ _ sepL rest := lhs | throwError "yolo_cancel_r: unexpected left side"
  let_expr HStar.hStar _ _ _ _ hra rhs₁ := rhs | throwError "yolo_cancel_r: unexpected right side"
  let_expr HStar.hStar _ _ _ _ hrg sepR := rhs₁ | throwError "yolo_cancel_r: unexpected right side"
  let_expr sep L := sepL | throwError "yolo_cancel_r: expected `sep _` on the left"
  let_expr sep R := sepR | throwError "yolo_cancel_r: expected `sep _` on the right"
  let some Ls ← listLit? L | throwError "yolo_cancel_r: left list is not a literal"
  let R ← whnfD R
  let_expr List.cons _ h l := R | throwError "yolo_cancel_r: right list is empty"
  let j := j.getNat
  unless j < Ls.size do throwError "yolo_cancel_r: index out of range"
  unless ← withAssignableSyntheticOpaque (isDefEq Ls[j]! h) do
    throwError "yolo_cancel_r: item {j} does not match"
  let A := Ls[:j].toArray
  let B := Ls[j+1:].toArray
  -- the new goal reuses the heads (instances, `sep`) of the old one
  let star := lhs.appFn!.appFn!
  let lhs' := mkApp2 star (mkApp sepL.appFn! (mkListLit (A ++ B))) rest
  let rhs' := mkApp2 star hra (mkApp2 star hrg (mkApp sepR.appFn! l))
  let newGoal ← mkFreshExprSyntheticOpaqueMVar (mkApp2 t.appFn!.appFn! lhs' rhs') (← g.getTag)
  g.assign (mkAppN (mkConst ``cancel_r_split)
    #[mkListLit A, mkListLit B, l, h, hra, hrg, newGoal])
  replaceMainGoal [newGoal.mvarId!]
