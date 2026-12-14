import Navier.Semantics.VolterraProbeObservation
import Navier.Semantics.GaussianSeries

/-! Signed probes, physical normalization, and an infinite spectral tail. -/

namespace Navier.Semantics.FourierProbeExamples

open Filter Set Finset HybridModel FieldSampling CyclicSpectrum CyclicTransport
open VolterraComparison VolterraDiffusion DissolutionKinetics
open scoped NNReal Topology Fin.IntCast

noncomputable section

private def constantProbe (value : ℝ) : FourierBackground.Profile where
  amplitude k := if k = 0 then (value : ℂ) else 0
  summable_norm := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [hk])

theorem constant_probe (value : ℝ) (field : ℤ → ℂ) :
    (constantProbe value).observe field = value * (field 0).re := by
  rw [FourierBackground.Profile.observe, tsum_eq_single 0]
  · simp [constantProbe, Complex.mul_re]
  · intro k hk
    simp [constantProbe, hk]

theorem zero_probe (field : ℤ → ℂ) : (constantProbe 0).observe field = 0 := by
  rw [constant_probe, zero_mul]

theorem constant_probe_inventory {T : ℝ} (history : History T)
    (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position initial t : ℝ) :
    (constantProbe 1).observe (fun k => fieldCoefficient D v length position k initial history.rate t) +
      history.stock t = initial + history.initialStock := by
  rw [constant_probe, one_mul, fieldCoefficient_zero_mode]
  simp only [Complex.add_re, Complex.ofReal_re, History.stock]
  ring

theorem length_two_mean :
    (constantProbe (1 / 2)).observe (fun k => if k = 0 then 2 else 0) = 1 := by
  rw [constant_probe]
  norm_num

theorem zero_time_probe (probe : FourierBackground.Profile)
    (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    (initial : ℤ → ℂ) (rate : ℝ → ℝ) :
    probe.observe (fun k => fieldCoefficient D v length position k (initial k) rate 0) =
      probe.observe initial := by
  simp only [fieldCoefficient_zero]

private def sineProbe : FourierBackground.Profile where
  amplitude k := if k = 1 then Complex.I else 0
  summable_norm := summable_of_ne_finset_zero (s := {1}) (by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [hk])

/-- The conjugation in the amount pairing fixes the sign of the sine observation. -/
theorem signed_sine_probe :
    sineProbe.observe (fun k => if k = 1 then Complex.I / 4 else 0) = 1 / 4 := by
  rw [FourierBackground.Profile.observe_single]
  norm_num [sineProbe, Complex.mul_re, Complex.mul_im]

private def gaussianProbe (decay : {a : ℝ // 0 < a})
    (length : {L : ℝ // 0 < L}) (center : ℝ) : FourierBackground.Profile where
  amplitude k := (GaussianSeries.envelope decay k : ℂ) * star (phase length k center)
  summable_norm := by
    have norms : (fun k => ‖(GaussianSeries.envelope decay k : ℂ) * star (phase length k center)‖) =
        GaussianSeries.envelope decay := by
      funext k
      rw [norm_mul, norm_star, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (GaussianSeries.envelope_nonnegative _ _)]
    rw [norms]
    exact GaussianSeries.envelope_summable decay.property

theorem gaussian_probe_tail (decay : {a : ℝ // 0 < a})
    (length : {L : ℝ // 0 < L}) (center : ℝ) (retained : Finset ℤ) :
    (gaussianProbe decay length center).tail retained = GaussianSeries.tail decay retained := by
  simp [FourierBackground.Profile.tail, gaussianProbe, GaussianSeries.tail,
    phase_norm, abs_of_nonneg (GaussianSeries.envelope_nonnegative _ _)]

theorem gaussian_probe_mean (decay : {a : ℝ // 0 < a})
    (length : {L : ℝ // 0 < L}) (center amount : ℝ) :
    (gaussianProbe decay length center).observe (fun k => if k = 0 then (amount : ℂ) else 0) = amount := by
  rw [FourierBackground.Profile.observe_single]
  simp [gaussianProbe, GaussianSeries.envelope, phase, waveNumber]

/-- A mode escaping every fixed cutoff still contributes when its amplitude has no uniform cap. -/
theorem unbounded_escaping_mode (k : ℤ) :
    (gaussianProbe ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ 0).observe
      (fun j => if j = k then (Real.exp ((k : ℝ)^2) : ℂ) else 0) = 1 := by
  rw [FourierBackground.Profile.observe_single]
  simp only [gaussianProbe, phase, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, star_one, mul_one, GaussianSeries.envelope, neg_one_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← Real.exp_add]
  simp

theorem escaped_mode_fixed_coefficient (k : ℤ) :
    ∀ᶠ n : ℕ in atTop, (if k = (n : ℤ) then (Real.exp ((n : ℝ)^2) : ℂ) else 0) = 0 := by
  filter_upwards [eventually_gt_atTop k.natAbs] with n hn
  have distinct : k ≠ (n : ℤ) := by
    intro h
    rw [h, Int.natAbs_natCast] at hn
    exact (lt_irrefl n) hn
  simp [distinct]

end
end Navier.Semantics.FourierProbeExamples

/-- info: 'Navier.Semantics.FourierProbeExamples.constant_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.constant_probe

/-- info: 'Navier.Semantics.FourierProbeExamples.zero_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.zero_probe

/-- info: 'Navier.Semantics.FourierProbeExamples.constant_probe_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.constant_probe_inventory

/-- info: 'Navier.Semantics.FourierProbeExamples.length_two_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.length_two_mean

/-- info: 'Navier.Semantics.FourierProbeExamples.zero_time_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.zero_time_probe

/-- info: 'Navier.Semantics.FourierProbeExamples.signed_sine_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.signed_sine_probe

/-- info: 'Navier.Semantics.FourierProbeExamples.gaussian_probe_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.gaussian_probe_tail

/-- info: 'Navier.Semantics.FourierProbeExamples.gaussian_probe_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.gaussian_probe_mean

/-- info: 'Navier.Semantics.FourierProbeExamples.unbounded_escaping_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.unbounded_escaping_mode

/-- info: 'Navier.Semantics.FourierProbeExamples.escaped_mode_fixed_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierProbeExamples.escaped_mode_fixed_coefficient
