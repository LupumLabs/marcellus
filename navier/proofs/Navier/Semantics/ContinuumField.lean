import Navier.Semantics.FourierDensity
import Navier.Semantics.SourceSpectrum

/-! A continuous spatial representative of the existing emitted amount coefficients. -/

namespace Navier.Semantics.FourierBackground.Profile

open Set MeasureTheory CyclicTransport
open scoped NNReal

noncomputable section

variable (p : Profile) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
  (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
  {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
  (continuous : ContinuousOn rate (Icc 0 t))
  (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q)

theorem fieldProfile_coefficient (k : ℤ) :
    (∫ x in 0..(length : ℝ),
      ((p.fieldProfile D diffusion v length position time Q continuous bounded).density length x : ℂ) *
        star (phase length k x)) =
      fieldCoefficient D v length position k ((length : ℂ) * p.observedAmplitude k) rate t := by
  rw [density_coefficient, fieldProfile_observedAmplitude]
  field_simp [Complex.ofReal_ne_zero.mpr length.property.ne']

/-- The existing spectral observation is exactly a spatial weighted-amount integral. -/
theorem fieldProfile_probe_integral (probe : Profile) :
    (∫ x in 0..(length : ℝ), probe.density length x *
      (p.fieldProfile D diffusion v length position time Q continuous bounded).density length x) =
      probe.observe (fun k => fieldCoefficient D v length position k
        ((length : ℂ) * p.observedAmplitude k) rate t) := by
  rw [integral_eq_observe_coefficient]
  simp only [fieldProfile_coefficient]

theorem fieldProfile_inventory :
    (∫ x in 0..(length : ℝ),
      (p.fieldProfile D diffusion v length position time Q continuous bounded).density length x) =
      (∫ x in 0..(length : ℝ), p.density length x) + ∫ u in 0..t, rate u := by
  rw [density_integral, density_integral]
  simp only [fieldProfile, fieldCoefficient_zero_mode, p.observedAmplitude_zero]
  have eq : (length : ℂ) *
      (((length : ℂ) * ((p.amplitude 0).re : ℂ) + (∫ u in 0..t, rate u : ℝ)) / (length : ℂ)) =
      (length : ℂ) * ((p.amplitude 0).re : ℂ) + (∫ u in 0..t, rate u : ℝ) := by field_simp [Complex.ofReal_ne_zero.mpr length.property.ne']
  simpa using congrArg Complex.re eq

theorem fieldProfile_zero {rate : ℝ → ℝ} (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 0)) (bounded : ∀ u ∈ Icc 0 0, |rate u| ≤ Q)
    (x : ℝ) :
    (p.fieldProfile D diffusion v length position (t := 0) le_rfl Q continuous bounded).density length x =
      p.density length x := by
  simp only [density, fieldProfile, fieldCoefficient_zero]
  have cancel (k : ℤ) : (length : ℂ) * p.observedAmplitude k / (length : ℂ) = p.observedAmplitude k := by
    field_simp [Complex.ofReal_ne_zero.mpr length.property.ne']
  simp_rw [cancel]
  exact p.density_observedAmplitude length x

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile_coefficient

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile_probe_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile_probe_integral

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile_inventory

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile_zero
