import Max.BackwardEuler.BoundaryReturnRegressions

/-! A surrogate can spend both residual error budgets at equality. -/

namespace Max.ReportedResidualControl

set_option autoImplicit false

open BoundaryReturnRegressions (unitForm)
open LocalResidualTarget (HasTail)

private def I : ℚ →ₗ[ℚ] ℚ := LinearMap.id
private def W : ℚ →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • I

private theorem tail : HasTail unitForm unitForm I I I W ((1 / 2 : ℚ)^2) := by
  have metric : PassiveFeedback.IsMetric unitForm :=
    ⟨⟨mul_comm⟩, fun _ nonzero => mul_self_pos.mpr nonzero⟩
  refine ⟨metric, metric, LinearMap.comp_id W, by norm_num, fun x => ?_⟩
  simp [I, W, LocalResidualTarget.remainder_apply, smul_eq_mul]
  nlinarith

/-- The true residual equals one and its surrogate equals zero. Both half-unit charges
are necessary, even with exact arithmetic and a compatible zero load. -/
theorem both_surrogate_charges :
    let raw := I 1 - W 0
    unitForm (raw - I 0) (raw - I 0) = 1 ∧
      (1 / 2 * (0 + 1) : ℚ)^2 < unitForm (raw - I 0) (raw - I 0) ∧
      (1 / 2 * 1 : ℚ)^2 < unitForm (raw - I 0) (raw - I 0) ∧
      unitForm (raw - I 0) (raw - I 0) ≤ (1 / 2 * (0 + 1) + 1 / 2 * 1 + 0 : ℚ)^2 := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have evaluation (r : ℚ) : unitForm (W r) (W r) ≤ (1 / 2 : ℚ)^2 * unitForm r r := by
    simp [W, I, smul_eq_mul]
    nlinarith
  have bound := tail.reported_surrogate_error_le (y := 0) (b := 0) (by rfl) 1 0 (I 1 - W 0) 0
    (η := 0) (ω := 1) (Λ := 1 / 2) (ρ := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) evaluation (by decide +kernel)
  simpa only [zero_add] using bound

end Max.ReportedResidualControl
