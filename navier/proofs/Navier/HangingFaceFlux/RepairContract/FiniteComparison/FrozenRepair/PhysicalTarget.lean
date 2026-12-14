import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory

/-! Replacing a target by its physical flux preserves the shared-data projections. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak Green's identity supplies `q - j ∈ homogeneousᗮ` when the potential
difference has zero Dirichlet trace. Equal weak divergence gives `t - j ∈ homogeneous`. -/
theorem objective_sq_of_physical_target (homogeneous : Submodule ℝ E) {t q j : E}
    (sameDivergence : t - j ∈ homogeneous) (sameTrace : q - j ∈ homogeneousᗮ) :
    ‖q - t‖ ^ 2 = ‖j - t‖ ^ 2 + ‖q - j‖ ^ 2 := by
  have difference : j - t ∈ homogeneous := by
    simpa only [neg_sub] using homogeneous.neg_mem sameDivergence
  have split := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (j - t) (q - j)
    (Submodule.inner_right_of_mem_orthogonal difference sameTrace)
  rw [show j - t + (q - j) = q - t by abel] at split
  simpa only [pow_two] using split

/-- The objective shift is constant on the affine fiber. Its projection is unchanged. -/
theorem affine_physicalization (homogeneous directions : Submodule ℝ E)
    [directions.HasOrthogonalProjection] (directions_divFree : directions ≤ homogeneous)
    {a q j : E} (sameDivergence : a - j ∈ homogeneous)
    (sameTrace : q - j ∈ homogeneousᗮ) :
    affineMinimizer directions a q = affineMinimizer directions a j ∧
      minimumError directions a q ^ 2 = minimumError directions a j ^ 2 + ‖q - j‖ ^ 2 := by
  have minimizer : affineMinimizer directions a q = affineMinimizer directions a j :=
    (affineMinimizer_reuse_iff directions a j q).2
      (Submodule.orthogonal_le directions_divFree sameTrace)
  have feasibleDifference : affineMinimizer directions a j - j ∈ homogeneous := by
    rw [← sub_add_sub_cancel (affineMinimizer directions a j) a j]
    exact homogeneous.add_mem (directions_divFree (affineMinimizer_feasible directions a j))
      sameDivergence
  refine ⟨minimizer, ?_⟩
  simpa only [minimumError, minimizer] using
    objective_sq_of_physical_target homogeneous feasibleDifference sameTrace

/-- Freezing uses the same inherited field after physicalization. Its squared minimum
shifts by the same amount as the fresh squared minimum. -/
theorem frozen_physicalization (homogeneous old frozen : Submodule ℝ E)
    [old.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]
    (old_divFree : old ≤ homogeneous) (frozen_divFree : frozen ≤ homogeneous)
    {a q j : E} (sameDivergence : a - j ∈ homogeneous)
    (sameTrace : q - j ∈ homogeneousᗮ) :
    affineMinimizer frozen (affineMinimizer old a q) q =
      affineMinimizer frozen (affineMinimizer old a j) j ∧
    minimumError frozen (affineMinimizer old a q) q ^ 2 =
      minimumError frozen (affineMinimizer old a j) j ^ 2 + ‖q - j‖ ^ 2 := by
  rw [(affine_physicalization homogeneous old old_divFree sameDivergence sameTrace).1]
  have inheritedDivergence : affineMinimizer old a j - j ∈ homogeneous := by
    rw [← sub_add_sub_cancel (affineMinimizer old a j) a j]
    exact homogeneous.add_mem (old_divFree (affineMinimizer_feasible old a j)) sameDivergence
  exact affine_physicalization homogeneous frozen frozen_divFree inheritedDivergence sameTrace

/-- A comparison for the physical target transfers with the same constant and covers zero
fresh error without taking a ratio. -/
theorem frozen_comparison_of_physical_target (homogeneous old fresh frozen : Submodule ℝ E)
    [old.HasOrthogonalProjection] [fresh.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]
    (old_divFree : old ≤ homogeneous) (fresh_divFree : fresh ≤ homogeneous)
    (frozen_divFree : frozen ≤ homogeneous) {a q j : E} (sameDivergence : a - j ∈ homogeneous)
    (sameTrace : q - j ∈ homogeneousᗮ) {C : ℝ}
    (compares : ‖affineMinimizer fresh a j -
        affineMinimizer frozen (affineMinimizer old a j) j‖ ^ 2 ≤
      C ^ 2 * minimumError fresh a j ^ 2) :
    ‖affineMinimizer fresh a q - affineMinimizer frozen (affineMinimizer old a q) q‖ ^ 2 ≤
      C ^ 2 * minimumError fresh a q ^ 2 := by
  obtain ⟨freshField, freshEnergy⟩ :=
    affine_physicalization homogeneous fresh fresh_divFree sameDivergence sameTrace
  obtain ⟨frozenField, _⟩ :=
    frozen_physicalization homogeneous old frozen old_divFree frozen_divFree
      sameDivergence sameTrace
  rw [freshField, frozenField, freshEnergy]
  exact compares.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair
