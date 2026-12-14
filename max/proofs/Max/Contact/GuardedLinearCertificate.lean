import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic

/-! Exact affine contradiction replay over real variables. -/

namespace Max.GuardedLinearCertificate

open scoped BigOperators

set_option autoImplicit false

/-- A rational affine expression constrained to be nonnegative or positive. -/
structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  constant : ℚ
  strict : Bool

namespace Row

variable {n : ℕ}

noncomputable def eval (row : Row n) (x : Fin n → ℝ) : ℝ :=
  (∑ i, (row.coeff i : ℝ) * x i) + (row.constant : ℝ)

def Holds (row : Row n) (x : Fin n → ℝ) : Prop :=
  if row.strict then 0 < row.eval x else 0 ≤ row.eval x

def complement (row : Row n) : Row n :=
  ⟨fun i => -row.coeff i, -row.constant, !row.strict⟩

theorem holds_complement_iff (row : Row n) (x : Fin n → ℝ) :
    row.complement.Holds x ↔ ¬row.Holds x := by
  have evaluation : row.complement.eval x = -row.eval x := by
    simp [eval, complement, neg_mul, Finset.sum_neg_distrib, add_comm]
  unfold Holds
  rw [evaluation]
  cases strict : row.strict <;> simp [complement, strict, not_le, not_lt]

private def forBranch (row : Row n) (side : Bool) : Row n :=
  if side then row else row.complement

private def zero : Row n := ⟨fun _ => 0, 0, false⟩

private def add (left right : Row n) : Row n :=
  ⟨fun i => left.coeff i + right.coeff i, left.constant + right.constant,
    left.strict || right.strict⟩

private def scale (row : Row n) (weight : ℚ) : Row n :=
  ⟨fun i => weight * row.coeff i, weight * row.constant, decide (0 < weight) && row.strict⟩

private theorem zero_holds (x : Fin n → ℝ) : (zero : Row n).Holds x := by
  simp [Holds, eval, zero]

private theorem add_holds {left right : Row n} {x : Fin n → ℝ}
    (leftHolds : left.Holds x) (rightHolds : right.Holds x) : (left.add right).Holds x := by
  have evaluation : (left.add right).eval x = left.eval x + right.eval x := by
    simp only [eval, add, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    ac_rfl
  unfold Holds at leftHolds rightHolds ⊢
  rw [evaluation]
  cases leftStrict : left.strict <;> cases rightStrict : right.strict <;>
    simp [add, leftStrict, rightStrict] at leftHolds rightHolds ⊢
  · exact add_nonneg leftHolds rightHolds
  · exact add_pos_of_nonneg_of_pos leftHolds rightHolds
  · exact add_pos_of_pos_of_nonneg leftHolds rightHolds
  · exact add_pos leftHolds rightHolds

private theorem scale_holds {row : Row n} {weight : ℚ} {x : Fin n → ℝ}
    (nonneg : 0 ≤ weight) (holds : row.Holds x) : (row.scale weight).Holds x := by
  have evaluation : (row.scale weight).eval x = (weight : ℝ) * row.eval x := by
    simp [eval, scale, mul_add, Finset.mul_sum, mul_assoc]
  unfold Holds at holds ⊢
  rw [evaluation]
  by_cases positive : 0 < weight
  · cases strict : row.strict <;> simpa [scale, positive, strict] using holds
  · have zeroWeight : weight = 0 := le_antisymm (le_of_not_gt positive) nonneg
    subst weight
    simp [scale]

private def contradictory (row : Row n) : Bool :=
  (List.finRange n).all (fun i => decide (row.coeff i = 0)) &&
    decide (row.constant < 0 ∨ (row.constant = 0 ∧ row.strict = true))

private theorem contradictory_sound {row : Row n} {x : Fin n → ℝ}
    (passes : row.contradictory = true) (holds : row.Holds x) : False := by
  simp only [contradictory, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passes
  have coeffZero (i : Fin n) : row.coeff i = 0 := passes.1 i (List.mem_finRange i)
  have evaluation : row.eval x = (row.constant : ℝ) := by simp [eval, coeffZero]
  rcases passes.2 with negative | ⟨zeroConstant, strict⟩
  · have negativeReal : (row.constant : ℝ) < 0 := Rat.cast_lt_zero.mpr negative
    cases strict : row.strict
    · exact (not_le_of_gt negativeReal) (by simpa [Holds, strict, evaluation] using holds)
    · exact (not_lt_of_gt negativeReal) (by simpa [Holds, strict, evaluation] using holds)
  · simp [Holds, strict, evaluation, zeroConstant] at holds

end Row

/-- Extra rows are available in the true branch of their registered condition. -/
structure Guard (n : ℕ) where
  condition : Row n
  consequences : List (Row n)

structure Problem (n : ℕ) where
  premises : List (Row n)
  guards : List (Guard n)

/-- Indices refer to the problem's lists and to guard sides established along the branch. -/
inductive RowRef where
  | premise (index : ℕ)
  | branch (guard : ℕ) (side : Bool)
  | guarded (guard index : ℕ)

structure Term where
  row : RowRef
  weight : ℚ

inductive Certificate where
  | leaf (terms : List Term)
  | split (guard : ℕ) (whenTrue whenFalse : Certificate)

namespace Problem

variable {n : ℕ}

def PremisesHold (problem : Problem n) (x : Fin n → ℝ) : Prop :=
  ∀ row ∈ problem.premises, row.Holds x

/-- The semantic implications that an application must supply on its domain. -/
def GuardedRowsHold (problem : Problem n) (x : Fin n → ℝ) : Prop :=
  ∀ guard ∈ problem.guards, guard.condition.Holds x →
    ∀ row ∈ guard.consequences, row.Holds x

private abbrev BranchContext := List (ℕ × Bool)

private def BranchesHold (problem : Problem n) (ctx : BranchContext) (x : Fin n → ℝ) : Prop :=
  ∀ id side guard, (id, side) ∈ ctx → problem.guards[id]? = some guard →
    (guard.condition.forBranch side).Holds x

private theorem branchesHold_cons {problem : Problem n} {ctx : BranchContext}
    {x : Fin n → ℝ} {id : ℕ} {side : Bool} {guard : Guard n}
    (previous : problem.BranchesHold ctx x) (registered : problem.guards[id]? = some guard)
    (holds : (guard.condition.forBranch side).Holds x) :
    problem.BranchesHold ((id, side) :: ctx) x := by
  intro other otherSide otherGuard mem lookup
  rcases List.mem_cons.mp mem with same | old
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [registered] at lookup
    cases lookup
    exact holds
  · exact previous other otherSide otherGuard old lookup

private def resolve (problem : Problem n) (ctx : BranchContext) : RowRef → Option (Row n)
  | .premise index => problem.premises[index]?
  | .branch id side => do
    if (id, side) ∈ ctx then
      let guard ← problem.guards[id]?
      pure (guard.condition.forBranch side)
    else none
  | .guarded id index => do
    if (id, true) ∈ ctx then
      let guard ← problem.guards[id]?
      guard.consequences[index]?
    else none

private theorem resolve_holds {problem : Problem n} {ctx : BranchContext} {x : Fin n → ℝ}
    {ref : RowRef} {row : Row n} (premises : problem.PremisesHold x)
    (guarded : problem.GuardedRowsHold x) (branches : problem.BranchesHold ctx x)
    (resolved : problem.resolve ctx ref = some row) : row.Holds x := by
  cases ref with
  | premise index => exact premises row (List.mem_of_getElem? resolved)
  | branch id side =>
    by_cases mem : (id, side) ∈ ctx
    · simp only [resolve, if_pos mem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at resolved
      obtain ⟨guard, registered, rfl⟩ := resolved
      exact branches id side guard mem registered
    · simp [resolve, mem] at resolved
  | guarded id index =>
    by_cases mem : (id, true) ∈ ctx
    · simp only [resolve, if_pos mem, Option.bind_eq_bind, Option.bind_eq_some_iff] at resolved
      obtain ⟨guard, registered, consequence⟩ := resolved
      have condition : guard.condition.Holds x := branches id true guard mem registered
      exact guarded guard (List.mem_of_getElem? registered) condition row
        (List.mem_of_getElem? consequence)
    · simp [resolve, mem] at resolved

private def combine (problem : Problem n) (ctx : BranchContext) : List Term → Option (Row n)
  | [] => some Row.zero
  | term :: rest =>
    if 0 ≤ term.weight then do
      let row ← problem.resolve ctx term.row
      let sum ← problem.combine ctx rest
      pure ((row.scale term.weight).add sum)
    else none

private theorem combine_holds {problem : Problem n} {ctx : BranchContext} {x : Fin n → ℝ}
    {terms : List Term} {total : Row n} (premises : problem.PremisesHold x)
    (guarded : problem.GuardedRowsHold x) (branches : problem.BranchesHold ctx x)
    (combined : problem.combine ctx terms = some total) : total.Holds x := by
  induction terms generalizing total with
  | nil =>
    cases combined
    exact Row.zero_holds x
  | cons term rest restIH =>
    by_cases nonneg : 0 ≤ term.weight
    · simp only [combine, if_pos nonneg, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at combined
      obtain ⟨row, resolved, sum, remainder, rfl⟩ := combined
      exact Row.add_holds (Row.scale_holds nonneg (resolve_holds premises guarded branches resolved))
        (restIH remainder)
    · simp [combine, nonneg] at combined

private def checkIn (problem : Problem n) (ctx : BranchContext) : Certificate → Bool
  | .leaf terms =>
    match problem.combine ctx terms with
    | none => false
    | some total => total.contradictory
  | .split id whenTrue whenFalse =>
    match problem.guards[id]? with
    | none => false
    | some _ => problem.checkIn ((id, true) :: ctx) whenTrue &&
        problem.checkIn ((id, false) :: ctx) whenFalse

/-- Replay from an empty branch context. -/
def check (problem : Problem n) (certificate : Certificate) : Bool :=
  problem.checkIn [] certificate

private theorem checkIn_sound {problem : Problem n} {ctx : BranchContext} {x : Fin n → ℝ}
    {certificate : Certificate} (passes : problem.checkIn ctx certificate = true)
    (premises : problem.PremisesHold x) (guarded : problem.GuardedRowsHold x)
    (branches : problem.BranchesHold ctx x) : False := by
  induction certificate generalizing ctx with
  | leaf terms =>
    cases combined : problem.combine ctx terms with
    | none => simp [checkIn, combined] at passes
    | some total =>
      exact Row.contradictory_sound (by simpa only [checkIn, combined] using passes)
        (combine_holds premises guarded branches combined)
  | split id whenTrue whenFalse trueIH falseIH =>
    cases registered : problem.guards[id]? with
    | none => simp [checkIn, registered] at passes
    | some guard =>
      simp only [checkIn, registered, Bool.and_eq_true] at passes
      by_cases condition : guard.condition.Holds x
      · exact trueIH passes.1 (branchesHold_cons branches registered (side := true) condition)
      · exact falseIH passes.2 (branchesHold_cons branches registered (side := false)
          ((guard.condition.holds_complement_iff x).mpr condition))

theorem check_sound {problem : Problem n} {certificate : Certificate}
    (passes : problem.check certificate = true) {x : Fin n → ℝ}
    (premises : problem.PremisesHold x) (guarded : problem.GuardedRowsHold x) : False := by
  exact checkIn_sound passes premises guarded (by simp [BranchesHold])

end Problem

end Max.GuardedLinearCertificate
