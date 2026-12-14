import Navier.Stokes3Analytic.FiniteAmplitude.Endpoint
import Navier.Stokes3Analytic.FiniteAmplitude.EnergyControls

/-! Boundary cases for the gain endpoint and exact counterexamples to early rounding
and incorrect energy comparisons. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

theorem endpoint_two_signs_in_range :
    (0 < |endpointRadius| ∧ |endpointRadius| ≤ endpointRadius) ∧
      (0 < |-endpointRadius| ∧ |-endpointRadius| ≤ endpointRadius) := by
  simp [abs_of_pos endpointRadius_pos, endpointRadius_pos]

theorem endpoint_oddError_pos {a : ℝ} (ha : a ≠ 0) :
    0 < oddError endpointViscosity endpointStrain endpointWeight endpointSlope a endpointTime := by
  have hI : 0 < timeIntegral endpointSlope endpointTime := by
    unfold timeIntegral
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num [endpointSlope, endpointTime])))
      (by norm_num [endpointSlope])
  unfold oddError
  exact mul_pos (mul_pos (div_pos (mul_pos (by norm_num [endpointWeight]) (sq_pos_of_ne_zero ha))
    (by unfold endpointViscosity; positivity)) (Real.exp_pos _)) hI

/-- Even doubling the radius before squaring leaves the result below half the least
positive binary32 subnormal. Round-to-nearest binary32 therefore sends the square to zero. -/
theorem endpoint_amplitude_sq_below_binary32_half_subnormal :
    (2 * endpointRadius) ^ 2 < (1 : ℝ) / 2 ^ 150 := by
  norm_num [endpointRadius]

/-- The dimensionless grid would round the physical amplitude to zero if applied early. -/
theorem endpoint_amplitude_below_grid_half_step :
    endpointRadius < 1 / (2 * (EndpointUnits.scale : ℝ)) := by
  norm_num [endpointRadius, EndpointUnits.scale]

/-- For an aligned error, subtracting RMS error energy alone can falsely clear `1.8`. -/
theorem endpoint_missing_cross_term_counterexample :
    ∃ x error : ℝ, endpointLinearLower ≤ x ^ 2 ∧ 0 < error ∧ 0 < x - error ∧
      (9 / 5 : ℝ) < x ^ 2 - error ^ 2 ∧ (x - error) ^ 2 < (9 / 5 : ℝ) := by
  refine ⟨677 / 500, 7 / 500, ?_⟩
  norm_num [endpointLinearLower]

/-- At unit amplitude, projecting the discrepancy onto the first (odd) coordinate
hides the even part of the linear endpoint and lets an invalid error word clear `1.8`. -/
theorem endpoint_projected_error_counterexample :
    let u := EnergyControls.twoModeState (6 / 5) (8 / 5)
    let w := EnergyControls.twoModeState (6 / 5) 0
    let odd := fun v : EuclideanSpace ℝ (Fin 2) => EnergyControls.twoModeState (v 0) 0
    let c : EndpointUnits := ⟨2000000000, 0, 1800000000000000000⟩
    c.normLower = ‖u‖ ∧ c.errorUpper = ‖odd (odd w - u)‖ ∧
      ‖odd w - u‖ = 8 / 5 ∧ c.accepts = true ∧ normalizedGain 1 w < c.threshold := by
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, ?_⟩ <;>
    norm_num [EndpointUnits.normLower, EndpointUnits.errorUpper, EndpointUnits.threshold,
      EndpointUnits.scale, normalizedGain, EnergyControls.twoModeState, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]

/-- A negative signed RMS difference can have a square above the gain threshold. -/
theorem endpoint_rejects_negative_slack :
    let c : EndpointUnits := ⟨100000000, 2000000000, endpointCertificate.gainThreshold⟩
    c.accepts = false ∧ c.threshold < (c.normLower - c.errorUpper) ^ 2 := by
  constructor
  · rfl
  · norm_num [EndpointUnits.threshold, EndpointUnits.normLower, EndpointUnits.errorUpper,
      EndpointUnits.scale, endpointCertificate]

theorem endpoint_rejects_equal_target :
    ({ endpointCertificate with gainThreshold := 1812155778344856025 } : EndpointUnits).accepts =
      false := rfl

end Navier.Stokes3Analytic.FiniteAmplitude
