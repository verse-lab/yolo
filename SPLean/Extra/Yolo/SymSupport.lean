import Lean
import SPLean.Theories.HProp

/-!
# Yolo: `SymM` support

The unverified simplifier can run its term-level operations in Lean's `SymM`
monad (`Lean.Meta.Sym`), which maintains *maximal sharing* (hash-consing) of
expressions. With all atoms of the goal hash-consed, syntactic equality is
pointer equality, so the frequent "are these two heap predicates equal?" checks
can be answered without calling `isDefEq`; new terms are built with the
sharing-preserving `mkAppS*` builders instead of `mkAppM` (no type inference).

`SymM` is a `MetaM`-based monad; Yolo runs in `TacticM`. As `grind` does, we keep
the `Sym.Context`/`Sym.State` for the duration of one `hMain` call and lift
`SymM` actions into `MetaM` (`liftSym`).

The term-level mode is selected per `hMain` call (`EqMode`):

* `classic` — the original behaviour: every equality test is `isDefEq`;
* `fast`    — `==` (structural, hash-guarded) accept + rigid-head reject, `mkAppM`;
* `sym`     — `SymM`: hash-cons the goal, pointer-equality accept + rigid-head
              reject, `mkAppS*` builders.

All three produce identical results: the fast accept only fires on syntactically
equal terms (which `isDefEq` accepts without assigning anything), and the fast
reject only fires on applications with *distinct, non-`let` free-variable heads*,
which `isDefEq` can never unify (nothing to unfold, no proof irrelevance since
heap predicates are not proofs).
-/

open Lean Meta Elab Tactic
open Lean.Meta.Sym (SymM)

inductive EqMode where
  | classic | fast | sym
deriving Inhabited, BEq, Repr

register_option hsimp.eqMode : Nat := {
  defValue := 0
  descr    := "Yolo equality/term-building mode: 0 = classic isDefEq, 1 = fast (structural), \
               2 = SymM (hash-consed)"
}

def EqMode.ofNat : Nat → EqMode
  | 0 => .classic | 1 => .fast | _ => .sym

initialize yoloEqModeRef : IO.Ref EqMode ← IO.mkRef .classic
initialize yoloSymRef : IO.Ref (Option (Sym.Context × Sym.State)) ← IO.mkRef none

/-- Run `k` with a fresh `SymM` context (only in `sym` mode). -/
def withYoloSym (mode : EqMode) (k : TacticM α) : TacticM α := do
  yoloEqModeRef.set mode
  if mode == .sym then
    let (ctx, st) ← (SymM.run (do return (← read, ← get)) : MetaM _)
    -- keep atoms as they are: do not unfold reducible constants / fold projections
    let ctx := { ctx with config := { ctx.config with enforceUnfoldReducible := false,
                                                       enforceFoldProjs := false } }
    yoloSymRef.set (some (ctx, st))
  try k finally yoloSymRef.set none

/-- Lift a `SymM` action into `MetaM`, threading the current `hMain` call's state. -/
def liftSym (k : SymM α) : MetaM α := do
  let some (ctx, st) ← yoloSymRef.get | throwError "Yolo: SymM state not initialised"
  let (a, st) ← (k ctx).run st
  yoloSymRef.set (some (ctx, st))
  return a

/-- Hash-cons `e` (no-op unless in `sym` mode). -/
def yoloShare (e : Expr) : MetaM Expr := do
  if (← yoloEqModeRef.get) == .sym then liftSym (Sym.shareCommon e) else return e

/-- Sound, cheap test: `a` and `b` are applications whose heads are distinct
    free variables, neither of which is a `let`-variable. Such terms are never
    definitionally equal. Must be called in the goal's local context. -/
def rigidHeadMismatch (a b : Expr) : MetaM Bool := do
  let .fvar x := a.getAppFn | return false
  let .fvar y := b.getAppFn | return false
  if x == y then return false
  let lctx ← getLCtx
  let some dx := lctx.find? x | return false
  let some dy := lctx.find? y | return false
  return !dx.isLet && !dy.isLet

/-- Quick decision of `a =?= b` before falling back to `isDefEq`:
    `some true`/`some false` if decided, `none` otherwise. -/
def quickAtomEq (a b : Expr) : MetaM (Option Bool) := do
  match ← yoloEqModeRef.get with
  | .classic => return none
  | .fast =>
    if a == b then return some true
    if ← rigidHeadMismatch a b then return some false
    return none
  | .sym =>
    if Sym.isSameExpr a b then return some true
    if ← rigidHeadMismatch a b then return some false
    return none

/-! ## Builders for heap predicates

In `sym` mode they use the sharing-preserving `mkAppS*`; otherwise `mkAppM`
(as the original code). The partially applied heads are computed once. -/

structure HeadCache where
  hstar  : Expr  -- @HStar.hStar hProp hProp hProp inst
  hwand  : Expr  -- @HWand.hWand hProp hProp hProp inst
deriving Inhabited

initialize yoloHeadsRef : IO.Ref (Option HeadCache) ← IO.mkRef none

def getHeads : MetaM HeadCache := do
  if let some h ← yoloHeadsRef.get then return h
  let e := mkConst ``hempty
  let hstar := (← mkAppM ``HStar.hStar #[e, e]).appFn!.appFn!
  let hwand := (← mkAppM ``HWand.hWand #[e, e]).appFn!.appFn!
  let h : HeadCache := { hstar, hwand }
  yoloHeadsRef.set (some h)
  return h

/-- Build `h₁ ∗ h₂`. -/
def mkHStar (a b : Expr) : MetaM Expr := do
  match ← yoloEqModeRef.get with
  | .sym => let h ← getHeads; liftSym do Sym.Internal.mkAppS₂ (← Sym.shareCommon h.hstar) a b
  | _ => mkAppM ``HStar.hStar #[a, b]

/-- Build `h₁ -∗ h₂`. -/
def mkHWand (a b : Expr) : MetaM Expr := do
  match ← yoloEqModeRef.get with
  | .sym => let h ← getHeads; liftSym do Sym.Internal.mkAppS₂ (← Sym.shareCommon h.hwand) a b
  | _ => mkAppM ``HWand.hWand #[a, b]

/-- Build `⌜p⌝`. -/
def mkHPure (p : Expr) : MetaM Expr := do
  match ← yoloEqModeRef.get with
  | .sym => liftSym do Sym.Internal.mkAppS (← Sym.shareCommon (mkConst ``hpure)) p
  | _ => mkAppM ``hpure #[p]
