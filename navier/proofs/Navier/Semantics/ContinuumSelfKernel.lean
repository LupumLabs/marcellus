import Navier.Semantics.CyclicSelfResponseLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The real continuum self-kernel and its integrable short-lag envelope. -/

namespace Navier.Semantics.CyclicTransport

open Filter Set MeasureTheory CyclicSpectrum
open scoped NNReal Topology

noncomputable section

/-- Its value at zero is an integration convention, not a pointwise heat-kernel value. -/
def continuumSelfKernel (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (t : ℝ) : ℝ :=
  (continuumSelfResponse D v length t).re

/-- The totalized series assigns zero at the excluded point. -/
theorem continuumSelfKernel_zero (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) :
    continuumSelfKernel D v length 0 = 0 := by
  simp [continuumSelfKernel, continuumSelfResponse]

theorem nodalSelfResponse_tendsto (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {t : ℝ} (time : 0 < t) :
    Tendsto (fun n : ℕ => (nodalSelfResponse (n + 1) D v length t : ℂ)) atTop
      (𝓝 (continuumSelfResponse D v length t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [nodalSelfResponse_uniform D diffusion v length time ⟨t, time.le⟩ positive]
    with n hn
  simpa only [dist_eq_norm] using hn t ⟨le_rfl, le_rfl⟩

theorem continuumSelfResponse_real (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {t : ℝ} (time : 0 < t) :
    (continuumSelfKernel D v length t : ℂ) = continuumSelfResponse D v length t := by
  have imaginary := Complex.continuous_im.continuousAt.tendsto.comp
    (nodalSelfResponse_tendsto D diffusion v length time)
  simp only [Function.comp_def, Complex.ofReal_im] at imaginary
  have zero : (continuumSelfResponse D v length t).im = 0 :=
    tendsto_nhds_unique imaginary tendsto_const_nhds
  apply Complex.ext <;> simp [continuumSelfKernel, zero]

theorem nodalSelfKernel_tendsto (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {t : ℝ} (time : 0 < t) :
    Tendsto (fun n : ℕ => nodalSelfResponse (n + 1) D v length t) atTop
      (𝓝 (continuumSelfKernel D v length t)) := by
  simpa only [Function.comp_def, Complex.ofReal_re, continuumSelfKernel] using
    Complex.continuous_re.continuousAt.tendsto.comp
      (nodalSelfResponse_tendsto D diffusion v length time)

theorem nodalSelfResponse_continuous (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) : Continuous (nodalSelfResponse cells D v length) := by
  have observed := FieldSampling.sample_continuous
    (coefficients D v (meshSpacing cells length)) (Pi.single (0 : Fin cells) 1)
    (Pi.single (0 : Fin cells) 1)
  change Continuous (fun t => (cells : ℝ) / length *
    FieldSampling.evolve (coefficients D v (meshSpacing cells length)) t (Pi.single (0 : Fin cells) 1) 0)
  convert observed.const_mul ((cells : ℝ) / length) using 1
  ext t
  simp [FieldSampling.sample, Pi.single_apply]

theorem nodalSelfResponse_smoothing {cells : ℕ} [NeZero cells] (D : ℝ≥0)
    (diffusion : 0 < (D : ℝ)) (v : ℝ) (length : {L : ℝ // 0 < L}) {t : ℝ} (time : 0 < t) :
    |nodalSelfResponse cells D v length t| ≤
      smoothingEnvelope (2 * D / (length : ℝ) ^ 2) ⟨1 / length, div_nonneg zero_le_one length.property.le⟩ t := by
  have positive := length.property
  let c := coefficients D v (meshSpacing cells length)
  have norm_bound : ‖∑ k : Fin cells, Complex.exp ((t : ℂ) * CyclicSpectrum.symbol c (frequency k))‖ ≤
      spectralSum (cells := cells) c t := by
    rw [spectralSum, ← Equiv.sum_comp frequency]
    apply norm_sum_le_of_le
    intro k _
    simp [Complex.norm_exp]
  calc
    _ = ‖(nodalSelfResponse cells D v length t : ℂ)‖ := by simp
    _ = (1 / (length : ℝ)) *
        ‖∑ k : Fin cells, Complex.exp ((t : ℂ) * CyclicSpectrum.symbol c (frequency k))‖ := by
      rw [nodalSelfResponse_formula, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos positive]
      simp only [one_div, c]
    _ ≤ (1 / (length : ℝ)) * (1 + Real.sqrt (Real.pi / (8 * (2 * D / (length : ℝ) ^ 2) * t))) :=
      mul_le_mul_of_nonneg_left (norm_bound.trans
        (spectralSum_smoothing c (by positivity) time (mesh_rate_lower D v length))) (by positivity)
    _ = _ := smoothingEnvelope_formula ⟨1 / length, div_nonneg zero_le_one length.property.le⟩ (by positivity) time

theorem continuumSelfKernel_smoothing (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {t : ℝ} (time : 0 < t) :
    |continuumSelfKernel D v length t| ≤
      smoothingEnvelope (2 * D / (length : ℝ) ^ 2) ⟨1 / length, div_nonneg zero_le_one length.property.le⟩ t :=
  le_of_tendsto ((nodalSelfKernel_tendsto D diffusion v length time).abs)
    (Eventually.of_forall (fun _ => nodalSelfResponse_smoothing D diffusion v length time))

theorem continuumSelfKernel_nonnegative (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {t : ℝ} (time : 0 < t) :
    0 ≤ continuumSelfKernel D v length t := by
  apply ge_of_tendsto (nodalSelfKernel_tendsto D diffusion v length time)
  apply Eventually.of_forall
  intro n
  unfold nodalSelfResponse
  apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) length.property.le)
  apply FieldSampling.evolve_nonnegative _ time.le
  intro j
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

theorem continuumSelfKernel_integrable (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {T : ℝ} (duration : 0 ≤ T) :
    IntervalIntegrable (continuumSelfKernel D v length) volume 0 T := by
  have measurable : AEStronglyMeasurable (continuumSelfKernel D v length) (volume.restrict (Ioc 0 T)) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (nodalSelfResponse_continuous (n + 1) D v length).aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun t ht => nodalSelfKernel_tendsto D diffusion v length ht.1)
  apply (smoothingEnvelope_integrable (2 * D / (length : ℝ) ^ 2)
    ⟨1 / length, div_nonneg zero_le_one length.property.le⟩ 0 T).mono_fun'
  · simpa only [uIoc_of_le duration] using measurable
  · rw [uIoc_of_le duration]
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using continuumSelfKernel_smoothing D diffusion v length ht.1)

theorem continuumSelfKernel_mass (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {T : ℝ} (duration : 0 ≤ T) :
    (∫ t in 0..T, |continuumSelfKernel D v length t|) ≤
      smoothingMass (2 * D / (length : ℝ) ^ 2) ⟨1 / length, div_nonneg zero_le_one length.property.le⟩ T := by
  rw [← smoothingEnvelope_integral]
  exact intervalIntegral.integral_mono_on_of_le_Ioo duration
    (continuumSelfKernel_integrable D diffusion v length duration).abs
    (smoothingEnvelope_integrable _ _ 0 T)
    (fun t ht => continuumSelfKernel_smoothing D diffusion v length ht.1)

end
end Navier.Semantics.CyclicTransport


/-- info: 'Navier.Semantics.CyclicTransport.nodalSelfResponse_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.nodalSelfResponse_tendsto

/-- info: 'Navier.Semantics.CyclicTransport.continuumSelfResponse_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSelfResponse_real

/-- info: 'Navier.Semantics.CyclicTransport.nodalSelfKernel_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.nodalSelfKernel_tendsto

/-- info: 'Navier.Semantics.CyclicTransport.nodalSelfResponse_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.nodalSelfResponse_continuous

/-- info: 'Navier.Semantics.CyclicTransport.nodalSelfResponse_smoothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.nodalSelfResponse_smoothing

/-- info: 'Navier.Semantics.CyclicTransport.continuumSelfKernel_smoothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSelfKernel_smoothing

/-- info: 'Navier.Semantics.CyclicTransport.continuumSelfKernel_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSelfKernel_nonnegative

/-- info: 'Navier.Semantics.CyclicTransport.continuumSelfKernel_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSelfKernel_integrable

/-- info: 'Navier.Semantics.CyclicTransport.continuumSelfKernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSelfKernel_mass


/-- info: 'Navier.Semantics.CyclicTransport.continuumSelfKernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSelfKernel_zero
