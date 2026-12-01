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

end KernelCost
