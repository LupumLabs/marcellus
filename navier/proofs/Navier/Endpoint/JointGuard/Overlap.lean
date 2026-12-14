import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conservative overlap remapping and the directional finite-volume benchmark. -/

namespace Navier.Endpoint.JointGuard

open Finset

noncomputable section

/-- The overlap measures partition both sets of physical cell masses. -/
structure Overlap (Old New : Type*) [Fintype Old] [Fintype New] where
  oldMass : Old → ℝ
  newMass : New → ℝ
  intersection : New → Old → ℝ
  oldMass_pos : ∀ i, 0 < oldMass i
  newMass_pos : ∀ j, 0 < newMass j
  intersection_nonneg : ∀ j i, 0 ≤ intersection j i
  row_mass : ∀ j, ∑ i, intersection j i = newMass j
  column_mass : ∀ i, ∑ j, intersection j i = oldMass i

namespace Overlap

variable {Old New : Type*} [Fintype Old] [Fintype New]

private theorem fiber_mass_pos {Piece Cell : Type*} [Fintype Piece] [DecidableEq Cell]
    (mass : Piece → ℝ) (cell : Piece → Cell) (positive : ∀ p, 0 < mass p)
    (covered : Function.Surjective cell) (i : Cell) :
    0 < ∑ p, if cell p = i then mass p else 0 := by
  obtain ⟨p, hp⟩ := covered i
  exact sum_pos' (fun q _ => ite_nonneg (positive q).le le_rfl)
    ⟨p, mem_univ p, by simpa only [hp, if_true] using positive p⟩

/-- Sum the lengths of registered common-refinement pieces by their old and new cells. -/
def ofRefinement {Piece : Type*} [Fintype Piece] (mass : Piece → ℝ)
    (oldCell : Piece → Old) (newCell : Piece → New) (positive : ∀ p, 0 < mass p)
    (oldCovered : Function.Surjective oldCell) (newCovered : Function.Surjective newCell) :
    Overlap Old New := by
  classical
  refine
    { oldMass := fun i => ∑ p, if oldCell p = i then mass p else 0
      newMass := fun j => ∑ p, if newCell p = j then mass p else 0
      intersection := fun j i => ∑ p, if oldCell p = i ∧ newCell p = j then mass p else 0
      oldMass_pos := fiber_mass_pos mass oldCell positive oldCovered
      newMass_pos := fiber_mass_pos mass newCell positive newCovered
      intersection_nonneg := fun _ _ => sum_nonneg fun p _ => ite_nonneg (positive p).le le_rfl
      row_mass := ?_
      column_mass := ?_ }
  · intro j
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    by_cases h : newCell p = j <;> simp [h, eq_comm]
  · intro i
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    by_cases h : oldCell p = i <;> simp [h, eq_comm]

variable (R : Overlap Old New)

def weight (j : New) (i : Old) : ℝ := R.intersection j i / R.newMass j

theorem weight_nonneg (j : New) (i : Old) : 0 ≤ R.weight j i :=
  div_nonneg (R.intersection_nonneg j i) (R.newMass_pos j).le

theorem row_sum (j : New) : ∑ i, R.weight j i = 1 := by
  simp only [weight, ← sum_div, R.row_mass, div_self (R.newMass_pos j).ne']

theorem mass_column_sum (i : Old) : ∑ j, R.newMass j * R.weight j i = R.oldMass i := by
  rw [← R.column_mass i]
  apply sum_congr rfl
  intro j _
  exact mul_div_cancel₀ _ (R.newMass_pos j).ne'

def remap (v : Old → ℝ) (j : New) : ℝ := ∑ i, R.weight j i * v i

theorem remap_const (c : ℝ) (j : New) : R.remap (fun _ => c) j = c := by
  simp only [remap, ← sum_mul, R.row_sum, one_mul]

theorem remap_lower_bound {v : Old → ℝ} {c : ℝ} (lower : ∀ i, c ≤ v i) (j : New) :
    c ≤ R.remap v j := by
  rw [← R.remap_const c j]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (R.weight_nonneg j i)

theorem remap_positive {v : Old → ℝ} (positive : ∀ i, 0 < v i) (j : New) :
    0 < R.remap v j := by
  have existsWeight : ∃ i, 0 < R.weight j i := by
    by_contra! nonpositive
    have sumNonpositive : ∑ i, R.weight j i ≤ 0 := sum_nonpos fun i _ => nonpositive i
    rw [R.row_sum] at sumNonpositive
    norm_num at sumNonpositive
  obtain ⟨i, hi⟩ := existsWeight
  exact sum_pos' (fun k _ => mul_nonneg (R.weight_nonneg j k) (positive k).le)
    ⟨i, mem_univ i, mul_pos hi (positive i)⟩

theorem remap_conservative (v : Old → ℝ) :
    (∑ j, R.newMass j * R.remap v j) = ∑ i, R.oldMass i * v i := by
  simp only [remap, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, R.mass_column_sum]

/-- The observation row induced on the old cells by the remap. -/
def pullback (row : New → ℝ) (i : Old) : ℝ := ∑ j, row j * R.weight j i

theorem observe_remap (row : New → ℝ) (v : Old → ℝ) :
    (∑ j, row j * R.remap v j) = ∑ i, R.pullback row i * v i := by
  simp only [remap, pullback, mul_sum, ← mul_assoc, sum_mul]
  exact sum_comm

/-- For stored density weights, convert to an integrated row before pulling it back. -/
def densityPullback (density : New → ℝ) (i : Old) : ℝ :=
  R.pullback (fun j => R.newMass j * density j) i / R.oldMass i

theorem observe_remap_density (density : New → ℝ) (v : Old → ℝ) :
    (∑ j, R.newMass j * density j * R.remap v j) =
      ∑ i, R.oldMass i * R.densityPullback density i * v i := by
  rw [R.observe_remap]
  apply sum_congr rfl
  intro i _
  simp only [densityPullback, mul_div_cancel₀ _ (R.oldMass_pos i).ne']

/-- The jump of the guard difference is one signed row applied to the same pre-cut state. -/
theorem directional_defect (oldFirst oldSecond : Old → ℝ) (newFirst newSecond : New → ℝ)
    (v : Old → ℝ) :
    ((∑ j, newFirst j * R.remap v j) - (∑ j, newSecond j * R.remap v j)) -
        ((∑ i, oldFirst i * v i) - (∑ i, oldSecond i * v i)) =
      ∑ i, (R.pullback (fun j => newFirst j - newSecond j) i -
        (oldFirst i - oldSecond i)) * v i := by
  simp only [← sum_sub_distrib, ← sub_mul]
  rw [R.observe_remap]
  simp only [← sum_sub_distrib, ← sub_mul]

theorem pullback_sum (row : New → ℝ) : ∑ i, R.pullback row i = ∑ j, row j := by
  unfold pullback
  rw [sum_comm]
  simp only [← mul_sum, R.row_sum, mul_one]

/-- A fixed observation integrates constants equally on both meshes, so only state variation
from a common reference value contributes to the jump. -/
theorem centered_defect_bound (oldRow : Old → ℝ) (newRow : New → ℝ) (v : Old → ℝ)
    {center radius : ℝ} (sameTotal : (∑ j, newRow j) = ∑ i, oldRow i)
    (spread : ∀ i, |v i - center| ≤ radius) :
    |∑ i, (R.pullback newRow i - oldRow i) * v i| ≤
      (∑ i, |R.pullback newRow i - oldRow i|) * radius := by
  let defect : Old → ℝ := fun i => R.pullback newRow i - oldRow i
  have zero : ∑ i, defect i = 0 := by
    simp only [defect, sum_sub_distrib, R.pullback_sum, sameTotal, sub_self]
  have centered : (∑ i, defect i * (v i - center)) = ∑ i, defect i * v i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, zero, zero_mul, sub_zero]
  change |∑ i, defect i * v i| ≤ (∑ i, |defect i|) * radius
  rw [← centered]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (spread i) (abs_nonneg _)

end Overlap

namespace DirectionalBenchmark

open MeasureTheory

def phi (x : ℝ) : ℝ := 2 * x - 1

def chi (x : ℝ) : ℝ := 6 * x ^ 2 - 6 * x + 1

def density (a b time x : ℝ) : ℝ := 1 + (a + time / 2) * phi x + b * chi x

def physicalGuardOne (a b time : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (1 + x) * density a b time x) - 37 / 24

def physicalGuardTwo (a b time : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (1 + x + chi x / 16) * density a b time x) - (37 / 24 + 1 / 100)

theorem physical_guard_one (a b time : ℝ) :
    physicalGuardOne a b time = (time - 1 / 2) / 12 + a / 6 := by
  let s := a + time / 2
  have expand (x : ℝ) : (1 + x) * density a b time x =
      (1 - s + b) + (1 + s - 5 * b) * x + (2 * s) * x ^ 2 + (6 * b) * x ^ 3 := by
    simp only [density, phi, chi, s]
    ring
  simp only [physicalGuardOne, expand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul (1 + s - 5 * b) (fun x => x)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, smul_eq_mul]
  norm_num [s]
  ring

private theorem chi_density_integral (a b time : ℝ) :
    (∫ x in (0 : ℝ)..1, chi x * density a b time x) = b / 5 := by
  let s := a + time / 2
  have expand (x : ℝ) : chi x * density a b time x =
      (1 - s + b) + (-6 + 8 * s - 12 * b) * x + (6 - 18 * s + 48 * b) * x ^ 2 +
        (12 * s - 72 * b) * x ^ 3 + (36 * b) * x ^ 4 := by
    simp only [density, phi, chi, s]
    ring
  simp only [expand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul (-6 + 8 * s - 12 * b) (fun x => x)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, smul_eq_mul]
  norm_num
  ring

theorem physical_guard_gap (a b time : ℝ) :
    physicalGuardOne a b time - physicalGuardTwo a b time = 1 / 100 - b / 80 := by
  have split (x : ℝ) : (1 + x + chi x / 16) * density a b time x =
      (1 + x) * density a b time x + (1 / 16) * (chi x * density a b time x) := by ring
  simp only [physicalGuardOne, physicalGuardTwo, split]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, chi_density_integral]
  all_goals try exact Continuous.intervalIntegrable (by unfold density phi chi; fun_prop) _ _
  ring

theorem physical_guard_two (a b time : ℝ) :
    physicalGuardTwo a b time = (time - 1 / 2) / 12 + a / 6 + b / 80 - 1 / 100 := by
  linarith [physical_guard_one a b time, physical_guard_gap a b time]

theorem physical_gap_bounds (a b time : ℝ) (parameter : |b| ≤ 1 / 100) :
    79 / 8000 ≤ physicalGuardOne a b time - physicalGuardTwo a b time ∧
      physicalGuardOne a b time - physicalGuardTwo a b time ≤ 81 / 8000 := by
  rw [physical_guard_gap]
  obtain ⟨lower, upper⟩ := abs_le.mp parameter
  constructor <;> linarith

def directionalBudget (N : ℕ) : ℝ := 113 / (150 * (N : ℝ))

/-- Simplify the accumulated projection allowance once its individual terms are bounded. -/
theorem directional_budget_from_projection (N : ℕ) (positive : 0 < N) :
    (4 / (3 * (N : ℝ))) ^ 2 * (3 / 8) *
      (13 / 100 + 1 + ((N : ℝ) - 1) * (113 / 100)) = directionalBudget N := by
  have nonzero : (N : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  unfold directionalBudget
  field_simp [nonzero]
  ring

/-- The analytic error must hold on every registered sample of the same physical history. -/
def DirectionalRate {Sample : Type*} (N : ℕ) (physicalGap numericalGap : Sample → ℝ) : Prop :=
  ∀ x, |numericalGap x - physicalGap x| ≤ directionalBudget N

theorem one_charge {Sample : Type*} {N : ℕ} {physicalGap numericalGap : Sample → ℝ}
    (rate : DirectionalRate N physicalGap numericalGap) {lower : ℝ}
    (numeric : ∀ x, lower ≤ numericalGap x) (x : Sample) :
    lower - directionalBudget N ≤ physicalGap x := by
  have bound := (abs_le.mp (rate x)).2
  linarith [numeric x]

def twoChargeReserve (N : ℕ) : ℝ := (79 / 8000 - directionalBudget N) - directionalBudget N

theorem two_charge {Sample : Type*} {N : ℕ} {physicalGap numericalGap : Sample → ℝ}
    (rate : DirectionalRate N physicalGap numericalGap)
    (control : ∀ x, 79 / 8000 ≤ physicalGap x) :
    ∀ x, twoChargeReserve N ≤ physicalGap x := by
  apply one_charge rate
  intro x
  have bound := (abs_le.mp (rate x)).1
  linarith [control x]

theorem two_charge_reserve_pos_iff (N : ℕ) (positive : 0 < N) :
    0 < twoChargeReserve N ↔ 153 ≤ N := by
  have castPositive : (0 : ℝ) < (N : ℝ) := by exact_mod_cast positive
  have denominator : (0 : ℝ) < 150 * (N : ℝ) := by positivity
  rw [twoChargeReserve, sub_pos, lt_sub_iff_add_lt, directionalBudget,
    ← add_div, div_lt_iff₀ denominator]
  constructor
  · intro strict
    by_contra! small
    have castSmall : (N : ℝ) ≤ 152 := by exact_mod_cast (show N ≤ 152 by omega)
    linarith
  · intro large
    have castLarge : (153 : ℝ) ≤ (N : ℝ) := by exact_mod_cast large
    linarith

theorem pilot_numerical_lower_pos_iff (N : ℕ) (positive : 0 < N) :
    (0 : ℝ) < 79 / 8000 - directionalBudget N ↔ 77 ≤ N := by
  have castPositive : (0 : ℝ) < (N : ℝ) := by exact_mod_cast positive
  have denominator : (0 : ℝ) < 150 * (N : ℝ) := by positivity
  rw [sub_pos, directionalBudget, div_lt_iff₀ denominator]
  constructor
  · intro strict
    by_contra! small
    have castSmall : (N : ℝ) ≤ 76 := by exact_mod_cast (show N ≤ 76 by omega)
    linarith
  · intro large
    have castLarge : (77 : ℝ) ≤ (N : ℝ) := by exact_mod_cast large
    linarith

theorem pilot_160 :
    directionalBudget 160 = 113 / 24000 ∧ 79 / 8000 - directionalBudget 160 = 31 / 6000 ∧
      twoChargeReserve 160 = 11 / 24000 ∧ 0 < twoChargeReserve 160 := by
  norm_num [directionalBudget, twoChargeReserve]

end DirectionalBenchmark

end
end Navier.Endpoint.JointGuard
