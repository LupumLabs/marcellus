import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening

/-! A scalar control isolates the weak orthogonality premise of the gradient anchor. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening

noncomputable section

/-- With zero data, the zero old field is an exact gradient anchor and its replacement
uses a legal homogeneous direction. If that direction pairs with gradients, the
least-change cost can be positive at zero gradient distance and exact fresh reuse fails. -/
theorem gradientAnchor_without_orthogonality :
    let G : Submodule ℝ ℝ := ⊤
    let old : Submodule ℝ ℝ := ⊥
    let fresh : Submodule ℝ ℝ := ⊤
    let lift : DataLift old (0 : ℝ →ₗ[ℝ] ℝ) := ⟨0, fun _ => rfl⟩
    let w := affineMinimizer fresh 0 1
    (0 : ℝ) ∈ G ∧ (1 : ℝ) ∈ G ∧ w - 0 ∈ fresh ∧ w - (w - 0) - 0 ∈ old ∧
      ¬ fresh ≤ Gᗮ ∧ Metric.infDist w (G : Set ℝ) < ‖w - (leastChange lift w : ℝ)‖ ∧
      w ∉ old := by
  dsimp only
  have hw : affineMinimizer (⊤ : Submodule ℝ ℝ) 0 1 = 1 := by
    simp [affineMinimizer, Submodule.starProjection_top]
  refine ⟨Submodule.mem_top, Submodule.mem_top, Submodule.mem_top, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [Metric.infDist_zero_of_mem Submodule.mem_top]
    have hOld {lift : DataLift (⊥ : Submodule ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ)} (w : ℝ) :
        (leastChange lift w : ℝ) = 0 := (Submodule.mem_bot ℝ).mp (leastChange lift w).property
    rw [hOld, hw]
    norm_num
  · simpa only [hw, Submodule.mem_bot] using (one_ne_zero : (1 : ℝ) ≠ 0)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening
