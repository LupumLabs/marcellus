import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Transfer joint retained moments by controlling the operator on the reference loads. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem power_apply_norm_le (A : E →ₗ[ℝ] E) {upper : ℝ} (nonnegative : 0 ≤ upper)
    (actionBound : ∀ w, ‖A w‖ ≤ upper * ‖w‖) (n : ℕ) (w : E) :
    ‖(A ^ n) w‖ ≤ upper ^ n * ‖w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A, pow_succ' upper, mul_assoc]
    exact (actionBound _).trans (mul_le_mul_of_nonneg_left ih nonnegative)

/-- The only mixed-operator errors are evaluated on the reference Krylov vectors. -/
theorem power_difference_le_directional_actions (A reference : E →ₗ[ℝ] E)
    {upper : ℝ} (nonnegative : 0 ≤ upper) (actionBound : ∀ w, ‖A w‖ ≤ upper * ‖w‖)
    (currentLoad referenceLoad : E) (n : ℕ) :
    ‖(A ^ n) currentLoad - (reference ^ n) referenceLoad‖ ≤
      upper ^ n * ‖currentLoad - referenceLoad‖ +
        ∑ j ∈ Finset.range n, upper ^ (n - 1 - j) * ‖(A - reference) ((reference ^ j) referenceLoad)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let error := (A ^ n) currentLoad - (reference ^ n) referenceLoad
    let defect := (A - reference) ((reference ^ n) referenceLoad)
    have splitError : (A ^ (n + 1)) currentLoad - (reference ^ (n + 1)) referenceLoad =
        A error + defect := by
      simp only [error, defect, pow_succ', map_sub, LinearMap.sub_apply]
      abel
    have tail :
        ∑ j ∈ Finset.range (n + 1), upper ^ (n + 1 - 1 - j) *
            ‖(A - reference) ((reference ^ j) referenceLoad)‖ =
          upper * (∑ j ∈ Finset.range n, upper ^ (n - 1 - j) *
            ‖(A - reference) ((reference ^ j) referenceLoad)‖) + ‖defect‖ := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, defect]
      congr 1
      apply Finset.sum_congr rfl
      intro j before
      have exponent : n - j = (n - 1 - j) + 1 := by
        have earlier := Finset.mem_range.mp before
        omega
      rw [exponent, pow_succ', mul_assoc]
    rw [splitError, tail, pow_succ', mul_assoc]
    calc
      ‖A error + defect‖ ≤ ‖A error‖ + ‖defect‖ := norm_add_le _ _
      _ ≤ upper * ‖error‖ + ‖defect‖ := add_le_add (actionBound _) le_rfl
      _ ≤ _ := by
        rw [← add_assoc, ← mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left ih nonnegative) le_rfl

/-- A cross moment uses two possibly different retained directions in the same physical space. -/
theorem joint_moment_le_directional_actions (A reference : E →ₗ[ℝ] E)
    {upper : ℝ} (nonnegative : 0 ≤ upper) (actionBound : ∀ w, ‖A w‖ ≤ upper * ‖w‖)
    (left oldLeft right oldRight : E) (n : ℕ) :
    |inner ℝ left ((A ^ n) right) - inner ℝ oldLeft ((reference ^ n) oldRight)| ≤
      ‖left - oldLeft‖ * (upper ^ n * ‖right‖) +
        ‖oldLeft‖ * (upper ^ n * ‖right - oldRight‖ +
          ∑ j ∈ Finset.range n, upper ^ (n - 1 - j) * ‖(A - reference) ((reference ^ j) oldRight)‖) := by
  have splitMoment :
      inner ℝ left ((A ^ n) right) - inner ℝ oldLeft ((reference ^ n) oldRight) =
        inner ℝ (left - oldLeft) ((A ^ n) right) +
          inner ℝ oldLeft ((A ^ n) right - (reference ^ n) oldRight) := by
    rw [inner_sub_left, inner_sub_right]
    abel
  rw [splitMoment]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (power_apply_norm_le A nonnegative actionBound n right) (norm_nonneg _))
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left
        (power_difference_le_directional_actions A reference nonnegative actionBound right oldRight n)
        (norm_nonneg _))

/-- Propagate joint moment errors to the retained polynomial score, with separate base error. -/
theorem retained_polynomial_score_error_le (count : ℕ) (weight moment referenceMoment budget : ℕ → ℝ)
    (base referenceBase : ℝ)
    (verified : ∀ j ∈ Finset.range count, |moment j - referenceMoment j| ≤ budget j) :
    |(base - ∑ j ∈ Finset.range count, weight j * moment j) -
        (referenceBase - ∑ j ∈ Finset.range count, weight j * referenceMoment j)| ≤
      |base - referenceBase| + ∑ j ∈ Finset.range count, |weight j| * budget j := by
  have sumDifference : (∑ j ∈ Finset.range count, weight j * (moment j - referenceMoment j)) =
      (∑ j ∈ Finset.range count, weight j * moment j) -
        (∑ j ∈ Finset.range count, weight j * referenceMoment j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have difference : (base - ∑ j ∈ Finset.range count, weight j * moment j) -
      (referenceBase - ∑ j ∈ Finset.range count, weight j * referenceMoment j) =
      (base - referenceBase) - ∑ j ∈ Finset.range count, weight j * (moment j - referenceMoment j) := by
    rw [sumDifference]
    abel
  rw [difference, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j member => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (verified j member) (abs_nonneg _)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
