import Lean
import Lean.Elab.Tactic
import Batteries.Lean.Meta.UnusedNames
import Qq
import Ssreflect.Lang


import Mathlib.Data.Set.Function
import Mathlib.Data.Int.Init

open Lean Lean.Expr Lean.Meta Qq
open Lean Elab Command Term Meta Tactic

register_simp_attr heapSimp
register_simp_attr disjE

-- partial def getList! (xs : Expr) : MetaM (List Expr) := do
--   match_expr xs with
--   | List.nil _ => return []
--   | List.cons _ x xs => do
--     let xs ← getList! xs
--     return x::xs
--   | _ => throwError "toLeanList: {xs} is not a list"

partial def getList! (xs : Syntax) : (List Syntax) :=
  match xs with
  | `(List.nil) => []
  | `(List.cons $x $xs) => x::getList! xs
  | _ => panic! "getList!: {xs} is not a list"

private def castToProp (e: Lean.Expr) : Lean.Elab.Tactic.TacticM (Option Q(Prop)) := do
  Qq.checkTypeQ (u := Lean.levelOne) e q(Prop)

def getGoalProp : Lean.Elab.Tactic.TacticM Q(Prop) := do
  let goal ← Lean.Elab.Tactic.getMainTarget
  match ← castToProp goal with
  | some qType => return qType
  | none => throwError "goal is not a proposition"


def delabAll :=
  (withOptions (fun _ => Options.empty.insert `pp.funBinderTypes true) $ PrettyPrinter.delab ·)

def delabPpAll :=
  (withOptions (fun _ => Options.empty.insert `pp.all true) $ PrettyPrinter.delab ·)


def delabNoNotations :=
  (withOptions (fun _ =>
    (((Options.empty.insert
      `pp.all true).insert
      `pp.universes false).insert
      `pp.deepTerms true).insert
      `pp.fullNames true) $ PrettyPrinter.delab ·)

def getGoalStxAll : Lean.Elab.Tactic.TacticM Syntax := do
  delabAll $ <- getMainTarget


initialize
  registerTraceClass `xsimp_step_l
initialize
  registerTraceClass `xsimp_step_r
initialize
  registerTraceClass `xsimp_step_lr
initialize
  registerTraceClass `xsimp
initialize
  registerTraceClass `xchange

initialize
  registerTraceClass `ysimp_step_l
initialize
  registerTraceClass `ysimp_step_r
initialize
  registerTraceClass `ysimp_step_lr
initialize
  registerTraceClass `ysimp
initialize
  registerTraceClass `ychange


abbrev HintExtState := List Syntax

abbrev RevExtState := List Ident


-- initialize hintExt : EnvExtension HintExtState ← registerEnvExtension (pure [])

-- initialize revExt : EnvExtension RevExtState ← registerEnvExtension (pure [])
--initialize hintExt : IO.Ref HintExtState ←  IO.mkRef []
--initialize revExt : IO.Ref RevExtState ←  IO.mkRef  []

initialize hintExt : SimpleScopedEnvExtension HintExtState HintExtState ←
  registerSimpleScopedEnvExtension {
    initial := default
    addEntry := fun _ s' => s'
  }

initialize revExt : SimpleScopedEnvExtension RevExtState RevExtState ←
  registerSimpleScopedEnvExtension {
    initial := default
    addEntry := fun _ s' => s'
  }


--#check SimpleScopedEnvExtension

syntax "{|" tacticSeq "|}" : term

macro_rules
  | `(term| {| $seq |}) => `(withMainContext do evalTactic $ <- `(tacticSeq| $seq))

initialize tacticScriptRef : IO.Ref (Std.HashMap Name  (Array (Array Syntax))) ← IO.mkRef ∅
initialize currentPositionInTacticScriptRef : IO.Ref (Std.HashMap Name ℕ) ← IO.mkRef ∅

--IO.mkRef #[]
--initialize currentPositionInTacticScriptRef : IO.Ref ℕ ← IO.mkRef 0

/-
def _root_.Lean.SimpleScopedEnvExtension.get [Inhabited σ] (ext : SimpleScopedEnvExtension α σ)
  [Monad m] [MonadEnv m] : m σ := do
  return ext.getState (<- getEnv)

def _root_.Lean.SimpleScopedEnvExtension.modify
  (ext : SimpleScopedEnvExtension α σ) (s : σ -> σ)
  [Monad m] [MonadEnv m] : m Unit := do
  Lean.modifyEnv (ext.modifyState · s)

initialize currentPositionInTacticScriptRef :
  SimpleScopedEnvExtension ℕ ℕ  <-
  registerSimpleScopedEnvExtension {
    initial := 0
    addEntry := fun _ s' => s'
  }
-/



/-
initialize tacticScript :
  SimpleScopedEnvExtension Syntax (Array Syntax) <-
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr el => arr.push el
  }



def _root_.Lean.SimpleScopedEnvExtension.get [Inhabited σ] (ext : SimpleScopedEnvExtension α σ)
  : MetaM σ := do
  return ext.getState (<- getEnv)

def _root_.Lean.SimpleScopedEnvExtension.modify
  (ext : SimpleScopedEnvExtension α σ) (s : σ -> σ)
 : MetaM Unit := do
  Lean.modifyEnv (ext.modifyState · s)

def tacticScript.push (s : Syntax) : TacticM Unit := do
  Lean.modifyEnv (fun env => tacticScript.addEntry env s)

-/


partial def repeat'' (tac : TacticM Unit) : TacticM Unit := do
  try
    withMainContext tac
  catch _ => return ()
  repeat'' tac

def _root_.Lean.TSyntax.isMVarStx (x : Term) : Bool :=
  match x with
  | `(?$_) => true
  | _ => false

  syntax "sdo" num tactic : tactic

partial def elabSDo (n : Nat) (tac : Lean.Elab.Tactic.TacticM Unit) : Lean.Elab.Tactic.TacticM Unit := do
  if n == 0 then
    return ()
  else
    tryGoal tac
    allGoal $ elabSDo (n - 1) tac

elab_rules : tactic
  | `(tactic| sdo $n $t) => do
    elabSDo n.getNat (elabTactic t)


-- #eval show MetaM (List Expr) from do
--   let x <- `(term| [true,true,true])
--   let x <- liftCommandElabM $ liftTermElabM $ Term.elabTerm x none
--   toLeanList x


/- Auxiliary Theory -/

theorem Function.invFunOn_app_eq (f : α -> β) [Nonempty α]
  (inj : Set.InjOn f s)
  (h : i ∈ s) : (f.invFunOn s (f i)) = i := by
  apply inj=> //
  srw (Function.invFunOn_apply_eq (f := f)) //

/-- Compatibility shim: `Int.le_induction_down` was removed from Mathlib after v4.26
    (copied verbatim from Mathlib v4.26 `Mathlib/Data/Int/Init.lean`). -/
@[elab_as_elim]
protected lemma Int.le_induction_down {m : ℤ} {motive : ∀ n, n ≤ m → Prop} (base : motive m m.le_refl)
    (pred : ∀ n hmn, motive n hmn → motive (n - 1) (by omega)) : ∀ n hmn, motive n hmn := fun n ↦
  Int.inductionOn' n m (fun _ ↦ base) (fun k hle _ hle' ↦ by omega)
    fun k hle hi _ ↦ pred k hle (hi hle)
