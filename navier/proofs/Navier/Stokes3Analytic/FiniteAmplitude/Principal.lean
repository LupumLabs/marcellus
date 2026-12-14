import Navier.Stokes3Analytic.FiniteAmplitude.Endpoint
import Navier.Stokes3Analytic.FiniteAmplitude.HalfShift

/-! The fixed-time energy test for an admitted real nonlinear trajectory. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

open MeasureTheory Set

/-- Input amplitude is in m/s and both norms are taken in the same physical RMS space. -/
theorem ParityTrajectory.endpoint_physical_gain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {forms : EnergyForms H endpointViscosity endpointStrain}
    {a : ℝ} {f : H} {p q u : ℝ → H} {oddSup : ℝ → ℝ}
    (h : ParityTrajectory forms endpointWeight endpointSlope endpointTime a f p q u oddSup)
    (ha₀ : 0 < |a|) (ha : |a| ≤ endpointRadius) (hlinear : endpointLinearLower ≤ ‖u endpointTime‖ ^ 2) :
    (181215 / 100000 : ℝ) < ‖p endpointTime + q endpointTime‖ ^ 2 / ‖p 0 + q 0‖ ^ 2 := by
  rw [← h.gain_eq_ratio]
  exact endpoint_gain_lower (h.energyBounds (by norm_num [endpointViscosity])) ha₀ ha hlinear

/-- An odd unit input and an admitted full trajectory give a gain in the original RMS norm. -/
theorem FullPerturbationTrajectory.endpoint_physical_gain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {forms : EnergyForms H endpointViscosity endpointStrain}
    {J : HalfShift H} {a : ℝ} {f : H} {w u : ℝ → H}
    (h : FullPerturbationTrajectory forms endpointTime a f w u)
    (G : HalfShiftEquivariance J forms) (hf : J.translate f = -f)
    (htube : ∀ᵐ t, t ∈ Icc 0 endpointTime → ∀ v : forms.domain, (v : H) = w t →
      forms.spatialSup (G.oddDomain v) ≤ endpointWeight * |a| * Real.exp (endpointSlope * t))
    (ha₀ : 0 < |a|) (ha : |a| ≤ endpointRadius)
    (hlinear : endpointLinearLower ≤ ‖u endpointTime‖ ^ 2) :
    (181215 / 100000 : ℝ) < ‖w endpointTime‖ ^ 2 / ‖w 0‖ ^ 2 := by
  have split := h.toParityTrajectory G hf
    (oddSup := fun t => endpointWeight * |a| * Real.exp (endpointSlope * t))
    (fun t _ => mul_nonneg (mul_nonneg (by norm_num [endpointWeight]) (abs_nonneg a))
      (Real.exp_pos _).le) (fun _ _ => le_rfl) htube
  simpa only [J.odd_add_even] using split.endpoint_physical_gain ha₀ ha hlinear

/-- Endpoint gain for the prescribed real cosine in an admitted repeated Fourier realization. -/
theorem RepeatedFourierEnergy.endpoint_physical_gain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {forms : EnergyForms H endpointViscosity endpointStrain}
    {base : Coeff} (M : RepeatedFourierEnergy forms base) {a : ℝ} {f : H} {w u : ℝ → H}
    (h : FullPerturbationTrajectory forms endpointTime a f w u)
    (hf : M.coefficients f = HalfShiftFourier.initialCoefficients)
    (hspatial : ∀ v : forms.domain, InX 0 HalfShiftFourier.lengths (M.coefficients (v : H)) →
      forms.spatialSup v ≤ normRho 0 HalfShiftFourier.lengths (M.coefficients (v : H)))
    (hwiener : ∀ t ∈ Icc 0 endpointTime, InX 0 HalfShiftFourier.lengths (M.coefficients (w t)) ∧
      normRho 0 HalfShiftFourier.lengths (M.coefficients (w t)) ≤
        endpointWeight * |a| * Real.exp (endpointSlope * t))
    (ha₀ : 0 < |a|) (ha : |a| ≤ endpointRadius)
    (hlinear : endpointLinearLower ≤ ‖u endpointTime‖ ^ 2) :
    (181215 / 100000 : ℝ) < ‖w endpointTime‖ ^ 2 / ‖w 0‖ ^ 2 := by
  have split := M.toParityTrajectory h hf hspatial hwiener
  simpa only [M.halfShift.odd_add_even] using split.endpoint_physical_gain ha₀ ha hlinear

end Navier.Stokes3Analytic.FiniteAmplitude
