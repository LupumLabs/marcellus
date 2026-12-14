import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening
import Mathlib.Algebra.Order.Chebyshev

/-! Finite histories measured in a single ambient norm. A signed row has an absolute
perturbation bound from the sum of step lengths. Squared lengths also suffice with
a step count, or with the endpoint identity for nested repairs of a fixed target.
For successive exact-data coarsenings, a common feasible field gives a different
Pythagorean identity, measuring loss of squared distance to that field. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- Sum of the lengths of the actual changes up to step `n`. -/
def pathLength (x : ℕ → E) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ‖x i - x (i + 1)‖

/-- Sum of the squared lengths of the same changes. -/
def squaredLoss (x : ℕ → E) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ‖x i - x (i + 1)‖ ^ 2

theorem endpoint_le_pathLength (x : ℕ → E) (n : ℕ) : ‖x 0 - x n‖ ≤ pathLength x n := by
  simpa only [pathLength, dist_eq_norm] using dist_le_range_sum_dist x n

/-- Cauchy–Schwarz gives the explicit dependence on the number of changes. -/
theorem pathLength_sq_le (x : ℕ → E) (n : ℕ) :
    pathLength x n ^ 2 ≤ n * squaredLoss x n := by
  simpa only [pathLength, squaredLoss, Finset.card_range] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => ‖x i - x (i + 1)‖))

section SignedObservation

variable [NormedSpace ℝ E]

theorem signed_change_le (row : E →L[ℝ] ℝ) (u v : E) :
    |row u - row v| ≤ ‖row‖ * ‖u - v‖ := by
  simpa only [map_sub, Real.norm_eq_abs] using row.le_opNorm (u - v)

/-- A strict initial margin pays for every change along an arbitrary history. -/
theorem positive_of_pathLength (row : E →L[ℝ] ℝ) (x : ℕ → E) (n : ℕ)
    (margin : ‖row‖ * pathLength x n < row (x 0)) : 0 < row (x n) := by
  have h := (le_abs_self _).trans ((signed_change_le row (x 0) (x n)).trans
    (mul_le_mul_of_nonneg_left (endpoint_le_pathLength x n) (norm_nonneg _)))
  linarith only [h, margin]

/-- Any checked squared endpoint bound gives a signed certificate. -/
theorem positive_of_endpoint_sq (row : E →L[ℝ] ℝ) {u v : E} {B : ℝ}
    (endpoint : ‖u - v‖ ^ 2 ≤ B) (initial : 0 < row u)
    (margin : ‖row‖ ^ 2 * B < (row u) ^ 2) : 0 < row v := by
  by_contra! hn
  have le : row u ≤ ‖row‖ * ‖u - v‖ :=
    calc
      row u ≤ row u - row v := by linarith
      _ ≤ _ := (le_abs_self _).trans (signed_change_le row u v)
  have hs := (sq_le_sq₀ initial.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 le
  rw [mul_pow] at hs
  exact (not_lt_of_ge (hs.trans (mul_le_mul_of_nonneg_left endpoint (sq_nonneg _)))) margin

theorem positive_of_counted_squaredLoss (row : E →L[ℝ] ℝ) (x : ℕ → E) (n : ℕ)
    (initial : 0 < row (x 0)) (margin : ‖row‖ ^ 2 * (n * squaredLoss x n) < (row (x 0)) ^ 2) :
    0 < row (x n) := by
  apply positive_of_endpoint_sq row _ initial margin
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
    (endpoint_le_pathLength x n)).trans (pathLength_sq_le x n)

end SignedObservation

section Projection

variable [InnerProductSpace ℝ E]

/-- A single feasible comparison field gives an exact energy account for successive
nearest-point projections. The target of each projection is the preceding state. -/
theorem common_field_energy (spaces : ℕ → Submodule ℝ E)
    [∀ i, (spaces i).HasOrthogonalProjection] (anchor x : ℕ → E) (z : E)
    (common : ∀ i, z - anchor i ∈ spaces i)
    (step : ∀ i, x (i + 1) = affineMinimizer (spaces i) (anchor i) (x i)) (n : ℕ) :
    ‖x 0 - z‖ ^ 2 = squaredLoss x n + ‖x n - z‖ ^ 2 := by
  induction n with
  | zero => simp [squaredLoss]
  | succ n ih =>
    have h := feasible_error_sq (spaces n) (q := x n) (common n)
    rw [minimumError, ← step n] at h
    rw [squaredLoss, Finset.sum_range_succ, ← squaredLoss]
    linarith only [h, ih]

/-- Nested repairs of a fixed target spend exactly the squared endpoint displacement,
so the signed margin test is independent of the number of levels. -/
theorem positive_of_nested_squaredLoss (row : E →L[ℝ] ℝ) (spaces : ℕ → Submodule ℝ E)
    [∀ i, (spaces i).HasOrthogonalProjection] (anchor : ℕ → E)
    (nested : ∀ i, spaces i ≤ spaces (i + 1))
    (inherited : ∀ i, anchor i - anchor (i + 1) ∈ spaces (i + 1)) (q : E) (n : ℕ) :
    let x := fun i => affineMinimizer (spaces i) (anchor i) q
    0 < row (x 0) → ‖row‖ ^ 2 * squaredLoss x n < (row (x 0)) ^ 2 → 0 < row (x n) := by
  intro x initial margin
  apply positive_of_endpoint_sq row _ initial margin
  rw [norm_sub_rev]
  exact le_of_eq <| (nested_projection_displacement_sq spaces anchor nested inherited q n).trans <|
    Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]

end Projection

section ExactData

open ExactDataCoarsening

variable [InnerProductSpace ℝ E] {D : Type*} [AddCommGroup D] [Module ℝ D]
variable (data : E →ₗ[ℝ] D) (old : ℕ → Submodule ℝ E)
  [∀ i, (oldDirections (old i) data).HasOrthogonalProjection]
  (lift : ∀ i, DataLift (old i) data) (x : ℕ → E)
  (step : ∀ i, x (i + 1) = (leastChange (lift i) (x i) : E))

include step in
/-- Every signed row factored through the common data retains its initial value. -/
theorem leastChange_history_data (n : ℕ) : data (x n) = data (x 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [step, leastChange_data]

include step in
/-- For a common exact representative, the squared least-change losses telescope
even on a nonnested sequence of old spaces. -/
theorem leastChange_history_energy {z : E} (mem : ∀ i, z ∈ old i) (matching : data z = data (x 0))
    (n : ℕ) : ‖x 0 - z‖ ^ 2 = squaredLoss x n + ‖x n - z‖ ^ 2 := by
  apply common_field_energy (fun i => oldDirections (old i) data)
    (fun i => (lift i).toLinearMap (x i)) x z
  · intro i
    exact (sub_mem_oldDirections_iff (lift i) (x i) ⟨z, mem i⟩).2
      (matching.trans (leastChange_history_data data old lift x step i).symm)
  · intro i
    exact (step i).trans (coe_leastChange (lift i) (x i))

end ExactData

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets
