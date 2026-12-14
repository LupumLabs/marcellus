import Navier.Semantics.CyclicDecay
import Navier.Semantics.CyclicKernel
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Mesh-uniform smoothing of the finite-ring source response. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset Set MeasureTheory HybridModel
open scoped NNReal

noncomputable section

private theorem gaussian_tail {a : ℝ} (positive : 0 < a) (n : ℕ) :
    (∑ k ∈ Finset.Ico 1 n, Real.exp (-a * (k : ℝ) ^ 2)) ≤ Real.sqrt (Real.pi / a) / 2 := by
  have decreasing : AntitoneOn (fun x : ℝ => Real.exp (-a * x ^ 2)) (Set.Icc 0 (n - 1 : ℕ)) := by
    intro x hx y hy ordered
    apply Real.exp_le_exp.mpr
    have squared := pow_le_pow_left₀ hx.1 ordered 2
    nlinarith
  have comparison := AntitoneOn.sum_le_integral (x₀ := 0) (a := n - 1)
    (by simpa using decreasing)
  simp only [zero_add] at comparison
  rw [sum_Ico_eq_sum_range]
  calc
    _ = ∑ k ∈ range (n - 1), Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      simp only [Nat.add_comm]
    _ ≤ ∫ x in (0 : ℝ)..(n - 1 : ℕ), Real.exp (-a * x ^ 2) := by
      simpa only [neg_mul] using comparison
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
      apply setIntegral_mono_set (integrable_exp_neg_mul_sq positive).integrableOn
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))
      exact Set.Ioc_subset_Ioi_self.eventuallyLE
    _ = _ := integral_gaussian_Ioi a

variable {cells : ℕ} [NeZero cells]

theorem spectralSum_smoothing (c : Coefficients) {d t : ℝ}
    (diffusion : 0 < d) (time : 0 < t)
    (scaling : d * (cells : ℝ) ^ 2 ≤ (c.right : ℝ) + c.left) :
    spectralSum (cells := cells) c t ≤ 1 + Real.sqrt (Real.pi / (8 * d * t)) := by
  have tail := gaussian_tail (show 0 < 8 * d * t by positivity) cells
  have bound := spectralSum_gaussian_tail c diffusion.le time.le scaling
  simp only [neg_mul] at tail bound
  linarith

/-- Its value at zero is only an integration convention, not a zero-lag bound. -/
def smoothingEnvelope (d : ℝ) (C : ℝ≥0) (t : ℝ) : ℝ :=
  C * (1 + Real.sqrt (Real.pi / (8 * d)) * t ^ (-(1 / 2 : ℝ)))

def smoothingMass (d : ℝ) (C : ℝ≥0) (T : ℝ) : ℝ :=
  C * (T + 2 * Real.sqrt (Real.pi / (8 * d)) * Real.sqrt T)

theorem smoothingEnvelope_formula {d t : ℝ} (C : ℝ≥0) (diffusion : 0 < d) (time : 0 < t) :
    C * (1 + Real.sqrt (Real.pi / (8 * d * t))) = smoothingEnvelope d C t := by
  have split : Real.pi / (8 * d * t) = (Real.pi / (8 * d)) / t := by ring
  rw [split, Real.sqrt_div (by positivity)]
  simp only [smoothingEnvelope, Real.rpow_neg time.le, Real.sqrt_eq_rpow, div_eq_mul_inv]

theorem smoothingEnvelope_integrable (d : ℝ) (C : ℝ≥0) (a b : ℝ) :
    IntervalIntegrable (smoothingEnvelope d C) volume a b := by
  have power := intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
    (by norm_num : -1 < -(1 / 2 : ℝ))
  exact ((continuous_const.intervalIntegrable (μ := volume) a b).add (power.const_mul _)).const_mul _

theorem smoothingEnvelope_integral (d : ℝ) (C : ℝ≥0) (T : ℝ) :
    (∫ t in 0..T, smoothingEnvelope d C t) = smoothingMass d C T := by
  have power := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
    (by norm_num : -1 < -(1 / 2 : ℝ))
  unfold smoothingEnvelope
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (power.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  norm_num [smoothingMass, ← Real.sqrt_eq_rpow]
  ring_nf
  simp

theorem smoothingMass_nonnegative (d : ℝ) (C : ℝ≥0) {T : ℝ} (time : 0 ≤ T) :
    0 ≤ smoothingMass d C T := by unfold smoothingMass; positivity

theorem smoothingMass_mono (d : ℝ) (C : ℝ≥0) {s t : ℝ} (ordered : s ≤ t) :
    smoothingMass d C s ≤ smoothingMass d C t := by
  unfold smoothingMass
  gcongr

theorem smoothingMass_zero (d : ℝ) (C : ℝ≥0) : smoothingMass d C 0 = 0 := by
  simp [smoothingMass]

end
end Navier.Semantics.CyclicSpectrum

namespace Navier.Semantics.CoupledAmount

open Set MeasureTheory HybridModel CyclicSpectrum
open scoped NNReal

noncomputable section

variable {cells : ℕ} [NeZero cells] {Grain : Type*} [Fintype Grain]

/-- Shared constants across a mesh family require both transport and volume scaling. -/
structure Model.DiffusiveScaling (m : Model cells Grain) (d : ℝ) (C : ℝ≥0) : Prop where
  diffusion_positive : 0 < d
  transport_lower : d * (cells : ℝ) ^ 2 ≤ (m.transport.right : ℝ) + m.transport.left
  volume_upper : (m.inverseVolume : ℝ) ≤ C * cells

theorem Model.spectralEnvelope_smoothing (m : Model cells Grain) {d : ℝ} {C : ℝ≥0}
    (scaling : m.DiffusiveScaling d C) {t : ℝ} (time : 0 < t) :
    m.spectralEnvelope t ≤ smoothingEnvelope d C t := by
  have ratio : (m.inverseVolume : ℝ) / cells ≤ C :=
    (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos cells))).mpr scaling.volume_upper
  calc
    _ = ((m.inverseVolume : ℝ) / cells) * spectralSum (cells := cells) m.transport t := by
      rw [div_eq_mul_inv]; rfl
    _ ≤ C * (1 + Real.sqrt (Real.pi / (8 * d * t))) :=
      mul_le_mul ratio (spectralSum_smoothing m.transport scaling.diffusion_positive time scaling.transport_lower)
        (spectralSum_positive _ _).le C.property
    _ = _ := smoothingEnvelope_formula C scaling.diffusion_positive time

theorem Model.responseKernel_smoothing (m : Model cells Grain) {d : ℝ} {C : ℝ≥0}
    (scaling : m.DiffusiveScaling d C) (sink source : Grain) {t : ℝ} (time : 0 < t) :
    |m.responseKernel sink source t| ≤ smoothingEnvelope d C t :=
  (m.responseKernel_spectral_bound sink source t).trans (m.spectralEnvelope_smoothing scaling time)

theorem Model.spectralEnvelope_smoothing_integral (m : Model cells Grain) {d : ℝ} {C : ℝ≥0}
    (scaling : m.DiffusiveScaling d C) {T : ℝ} (time : 0 ≤ T) :
    (∫ u in 0..T, m.spectralEnvelope (T - u)) ≤ smoothingMass d C T := by
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  rw [← smoothingEnvelope_integral]
  exact intervalIntegral.integral_mono_on_of_le_Ioo time
    (m.spectralEnvelope_continuous.intervalIntegrable 0 T) (smoothingEnvelope_integrable d C 0 T)
    (fun t ht => m.spectralEnvelope_smoothing scaling ht.1)

theorem Model.responseKernel_smoothing_integral (m : Model cells Grain) {d : ℝ} {C : ℝ≥0}
    (scaling : m.DiffusiveScaling d C) (sink source : Grain) {T : ℝ} (time : 0 ≤ T) :
    (∫ u in 0..T, |m.responseKernel sink source (T - u)|) ≤ smoothingMass d C T :=
  (m.responseKernel_spectral_integral sink source time).trans
    (m.spectralEnvelope_smoothing_integral scaling time)

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CyclicSpectrum.spectralSum_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.spectralSum_smoothing

/-- info: 'Navier.Semantics.CyclicSpectrum.smoothingEnvelope_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.smoothingEnvelope_formula

/-- info: 'Navier.Semantics.CyclicSpectrum.smoothingEnvelope_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.smoothingEnvelope_integrable

/-- info: 'Navier.Semantics.CyclicSpectrum.smoothingEnvelope_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.smoothingEnvelope_integral

/-- info: 'Navier.Semantics.CyclicSpectrum.smoothingMass_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.smoothingMass_nonnegative

/-- info: 'Navier.Semantics.CyclicSpectrum.smoothingMass_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.smoothingMass_mono

/-- info: 'Navier.Semantics.CyclicSpectrum.smoothingMass_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.smoothingMass_zero

/-- info: 'Navier.Semantics.CoupledAmount.Model.spectralEnvelope_smoothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.spectralEnvelope_smoothing

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_smoothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_smoothing

/-- info: 'Navier.Semantics.CoupledAmount.Model.spectralEnvelope_smoothing_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.spectralEnvelope_smoothing_integral

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_smoothing_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_smoothing_integral
