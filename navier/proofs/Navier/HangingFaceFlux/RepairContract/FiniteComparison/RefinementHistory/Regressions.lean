import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison

noncomputable section

private def releaseData (i : ℕ) : ℝ →ₗ[ℝ] ℝ := if i = 0 then LinearMap.id else 0

private def releaseAnchor (i : ℕ) : ℝ := if i = 0 then 0 else 1

/-- Checked constraint rows and an inherited anchor certify a nonzero history gain. -/
theorem factored_constraint_release_history (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n,
      ‖affineMinimizer (LinearMap.ker (releaseData (i + 1))) (releaseAnchor (i + 1)) 2 -
        affineMinimizer (LinearMap.ker (releaseData i)) (releaseAnchor i) 2‖ ^ 2 = (4 : ℝ) := by
  have step (i : ℕ) : LinearMap.ker (releaseData i) ≤ LinearMap.ker (releaseData (i + 1)) ∧
      releaseAnchor i - releaseAnchor (i + 1) ∈ LinearMap.ker (releaseData (i + 1)) :=
    constraint_fiber_subset_of_factor (releaseData i) (releaseData (i + 1)) 0
      (by simp [releaseData]) (by simp [releaseData])
  have h := nested_projection_telescope (fun i => LinearMap.ker (releaseData i)) releaseAnchor
    (fun i => (step i).1) (fun i => (step i).2) 2 n
  have hstart : minimumError (LinearMap.ker (releaseData 0)) (releaseAnchor 0) 2 = 2 := by
    norm_num [releaseData, releaseAnchor, minimumError, affineMinimizer, Real.norm_eq_abs]
  have hend : minimumError (LinearMap.ker (releaseData n)) (releaseAnchor n) 2 = 0 := by
    norm_num [releaseData, releaseAnchor, hn, minimumError, affineMinimizer,
      Submodule.starProjection_top]
  rw [hstart, hend] at h
  linarith only [h]

private def alternating (i : ℕ) : Submodule ℝ ℝ := if i % 2 = 0 then ⊥ else ⊤

private theorem alternating_step (i : ℕ) :
    ‖affineMinimizer (alternating (i + 1)) 0 1 - affineMinimizer (alternating i) 0 1‖ ^ 2 = 1 := by
  by_cases hi : i % 2 = 0
  · have hj : (i + 1) % 2 ≠ 0 := by omega
    norm_num [alternating, hi, hj, affineMinimizer, Submodule.starProjection_top, Real.norm_eq_abs]
  · have hj : (i + 1) % 2 = 0 := by omega
    norm_num [alternating, hi, hj, affineMinimizer, Submodule.starProjection_top, Real.norm_eq_abs]

/-- Releasing and reimposing a constraint can repeat unit changes with zero net change. -/
theorem alternating_projection_history (n : ℕ) :
    affineMinimizer (alternating (2 * n)) 0 1 = affineMinimizer (alternating 0) 0 1 ∧
      ∑ i ∈ Finset.range (2 * n),
        ‖affineMinimizer (alternating (i + 1)) 0 1 -
          affineMinimizer (alternating i) 0 1‖ ^ 2 = (2 * n : ℝ) := by
  constructor
  · have h : (2 * n) % 2 = 0 := by omega
    simp [alternating, h]
  · calc
      _ = ∑ _i ∈ Finset.range (2 * n), (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ => alternating_step i
      _ = _ := by simp

/-- Identical direction spaces can have disjoint affine fibers. -/
theorem shifted_singletons_same_minimum (r : ℝ) (hr : 0 < r) :
    let Z : Submodule ℝ ℝ := ⊥
    minimumError Z (-r) 0 = minimumError Z r 0 ∧
      ‖affineMinimizer Z r 0 - affineMinimizer Z (-r) 0‖ ^ 2 = 4 * r ^ 2 := by
  simp [minimumError, affineMinimizer, Real.norm_eq_abs, ← two_mul, abs_of_nonneg hr.le]
  ring

/-- In the same affine space a stale optimum can miss any positive budget at zero fresh error. -/
theorem unchanged_space_stale_optimum (budget : ℝ) (hbudget : 0 ≤ budget) :
    let Z : Submodule ℝ ℝ := ⊤
    minimumError Z 0 (budget + 1) = 0 ∧
      budget < ‖budget + 1 - affineMinimizer Z 0 0‖ := by
  simp [minimumError, affineMinimizer, Submodule.starProjection_top, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ budget + 1)]

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison
