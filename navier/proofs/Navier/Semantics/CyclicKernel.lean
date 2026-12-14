import Navier.Semantics.CyclicSpectrum
import Navier.Semantics.SourceResponse

/-! A concrete finite-spectrum bound for normalized source-to-sample responses. -/

namespace Navier.Semantics.CoupledAmount

open Finset Set MeasureTheory HybridModel FieldSampling CyclicSpectrum
open scoped NNReal

noncomputable section

variable {cells : ℕ} [NeZero cells] {Grain : Type*} [Fintype Grain]

def Model.spectralEnvelope (m : Model cells Grain) (t : ℝ) : ℝ :=
  m.inverseVolume * (cells : ℝ)⁻¹ * spectralSum (cells := cells) m.transport t

theorem Model.spectralEnvelope_continuous (m : Model cells Grain) :
    Continuous m.spectralEnvelope := by
  apply continuous_const.mul
  exact continuous_finsetSum _ (fun _ _ => (continuous_id.mul_const _).rexp)

theorem Model.spectralEnvelope_zero (m : Model cells Grain) :
    m.spectralEnvelope 0 = m.inverseVolume := by
  rw [spectralEnvelope, spectralSum_zero, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne cells)), mul_one]

theorem Model.spectralEnvelope_constant_mode (m : Model cells Grain) (t : ℝ) :
    (m.inverseVolume : ℝ) / cells ≤ m.spectralEnvelope t := by
  simpa [spectralEnvelope, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left (spectralSum_constant_mode (cells := cells) m.transport t)
      (show 0 ≤ (m.inverseVolume : ℝ) * (cells : ℝ)⁻¹ from
        mul_nonneg m.inverseVolume.property.le (by positivity))

theorem Model.spectralEnvelope_le_inverseVolume (m : Model cells Grain) {t : ℝ} (time : 0 ≤ t) :
    m.spectralEnvelope t ≤ m.inverseVolume := by
  have bound := mul_le_mul_of_nonneg_left (spectralSum_le_cells (cells := cells) m.transport time)
    (show 0 ≤ (m.inverseVolume : ℝ) * (cells : ℝ)⁻¹ from
      mul_nonneg m.inverseVolume.property.le (by positivity))
  simpa [spectralEnvelope, mul_assoc, Nat.cast_ne_zero.mpr (NeZero.ne cells)] using bound

theorem Model.responseKernel_spectral_bound (m : Model cells Grain) (sink source : Grain) (t : ℝ) :
    |m.responseKernel sink source t| ≤ m.spectralEnvelope t := by
  have mass : AmountComparison.amount (fun j => m.weight j source) = 1 := by
    simp only [AmountComparison.amount, abs_of_nonneg (m.weight_nonneg _ source)]
    exact m.weight_sum source
  unfold responseKernel spectralEnvelope
  rw [abs_mul, abs_of_nonneg m.inverseVolume.property.le, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ m.inverseVolume.property.le
  calc
    _ ≤ ∑ j, |m.weight j sink * evolve m.transport t (fun k => m.weight k source) j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, m.weight j sink * ((cells : ℝ)⁻¹ * spectralSum (cells := cells) m.transport t) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (m.weight_nonneg j sink)]
      apply mul_le_mul_of_nonneg_left _ (m.weight_nonneg j sink)
      simpa only [mass, mul_one] using evolve_bound m.transport t (fun k => m.weight k source) j
    _ = _ := by rw [← sum_mul, m.weight_sum sink, one_mul]

theorem Model.responseKernel_spectral_integral (m : Model cells Grain) (sink source : Grain)
    {t : ℝ} (time : 0 ≤ t) :
    (∫ u in 0..t, |m.responseKernel sink source (t - u)|) ≤
      ∫ u in 0..t, m.spectralEnvelope (t - u) := by
  exact intervalIntegral.integral_mono_on time
    (((m.responseKernel_continuous sink source).comp
      (continuous_const.sub continuous_id)).abs.intervalIntegrable 0 t)
    ((m.spectralEnvelope_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t)
    (fun u _ => m.responseKernel_spectral_bound sink source (t - u))

theorem Model.spectralEnvelope_integral_bound (m : Model cells Grain)
    {t : ℝ} (time : 0 ≤ t) :
    (∫ u in 0..t, m.spectralEnvelope (t - u)) ≤ t * m.inverseVolume := by
  have bound := intervalIntegral.integral_mono_on time
    ((m.spectralEnvelope_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable (μ := volume) 0 t)
    (fun u hu => m.spectralEnvelope_le_inverseVolume (sub_nonneg.mpr hu.2))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Function.comp_def, id_eq] using bound

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.Model.spectralEnvelope_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.spectralEnvelope_continuous

/-- info: 'Navier.Semantics.CoupledAmount.Model.spectralEnvelope_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.spectralEnvelope_zero

/-- info: 'Navier.Semantics.CoupledAmount.Model.spectralEnvelope_constant_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.spectralEnvelope_constant_mode

/-- info: 'Navier.Semantics.CoupledAmount.Model.spectralEnvelope_le_inverseVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.spectralEnvelope_le_inverseVolume

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_spectral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_spectral_bound

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_spectral_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_spectral_integral

/-- info: 'Navier.Semantics.CoupledAmount.Model.spectralEnvelope_integral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.spectralEnvelope_integral_bound
