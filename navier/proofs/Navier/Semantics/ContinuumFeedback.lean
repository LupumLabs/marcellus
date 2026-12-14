import Navier.Semantics.ContinuumField
import Navier.Semantics.ContinuumSelfKernel

/-! Source-point concentration retains the full causal emission history. -/

namespace Navier.Semantics.CyclicTransport

open Set MeasureTheory
open scoped NNReal

noncomputable section

/-- Absolute time integrals justify exchanging the mode sum and causal integral. -/
theorem sourceCoefficient_at_source (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) :
    ((∑' k, sourceCoefficient D v length position k rate t * phase length k position) /
      (length : ℂ)).re = ∫ u in 0..t, continuumSelfKernel D v length (t-u) * rate u := by
  have continuous' : ContinuousOn rate (uIcc 0 t) := by simpa [uIcc_of_le time] using continuous
  have integrable (k : ℤ) :=
    (sourceCoefficient_integrable D v length position k continuous').mul_const (phase length k position)
  have summable := sourceCoefficient_summable_integral_norm D diffusion v length position time Q continuous bounded
  have exchange : (∑' k, sourceCoefficient D v length position k rate t * phase length k position) =
      ∫ u in 0..t, ∑' k, (rate u : ℂ) * sourceMultiplier D v length position k (t-u) *
        phase length k position := by
    simp only [sourceCoefficient]
    simp_rw [← intervalIntegral.integral_mul_const]
    simp only [intervalIntegral.integral_of_le time]
    apply MeasureTheory.integral_tsum_of_summable_integral_norm
    · intro k
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le time).mp (integrable k)
    · simpa only [norm_mul, phase_norm, mul_one, intervalIntegral.integral_of_le time] using summable
  rw [exchange, ← intervalIntegral.integral_div]
  have integrand (u : ℝ) :
      (∑' k, (rate u : ℂ) * sourceMultiplier D v length position k (t-u) * phase length k position) /
        (length : ℂ) = (rate u : ℂ) * continuumSelfResponse D v length (t-u) := by
    have term (k : ℤ) : (rate u : ℂ) * sourceMultiplier D v length position k (t-u) *
        phase length k position =
        (rate u : ℂ) * Complex.exp (((t-u : ℝ) : ℂ) * continuumSymbol D v (waveNumber length k)) := by
      rw [sourceMultiplier]
      have phase_identity := phase_mul_star length k k position
      simp only [sub_self, phase, waveNumber, Int.cast_zero, mul_zero, zero_div, neg_zero,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero] at phase_identity
      change phase length k position * star (phase length k position) = 1 at phase_identity
      calc
        _ = (rate u : ℂ) * Complex.exp (((t-u : ℝ) : ℂ) * continuumSymbol D v (waveNumber length k)) *
            (phase length k position * star (phase length k position)) := by ring
        _ = _ := by rw [phase_identity, mul_one]
    simp_rw [term]
    rw [tsum_mul_left, continuumSelfResponse]
    ring
  simp_rw [integrand]
  have real_integral : (∫ u in 0..t, (rate u : ℂ) * continuumSelfResponse D v length (t-u)) =
      ∫ u in 0..t, ((continuumSelfKernel D v length (t-u) * rate u : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le time
    intro u hu
    dsimp only
    rw [← continuumSelfResponse_real D diffusion v length (sub_pos.mpr hu.2)]
    push_cast
    ring
  rw [real_integral, intervalIntegral.integral_ofReal, Complex.ofReal_re]

end
end Navier.Semantics.CyclicTransport

namespace Navier.Semantics.FourierBackground.Profile

open Set MeasureTheory CyclicTransport
open scoped NNReal

noncomputable section

theorem background_observedAmplitude (p : Profile) (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (position : ℝ) {t : ℝ} (time : 0 ≤ t) :
    (∑' k, (Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) *
      p.observedAmplitude k * phase length k position).re) = p.background D v length position t := by
  let evolved : Profile := {
    amplitude := fun k => Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) * p.amplitude k
    summable_norm := p.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonpos_of_nonneg_of_nonpos time (continuumSymbol_re_nonpositive D v _)) }
  have paired (k : ℤ) : evolved.observedAmplitude k =
      Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) * p.observedAmplitude k := by
    have conjugate : star (Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length (-k)))) =
        Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) := by
      simpa [sourceMultiplier, phase] using congrArg star (sourceMultiplier_neg D v length 0 k t)
    change (Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) * p.amplitude k +
      star (Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length (-k))) * p.amplitude (-k))) / 2 = _
    rw [star_mul', conjugate, observedAmplitude]
    ring
  calc
    _ = ∑' k, (evolved.observedAmplitude k * phase length k position).re := by simp_rw [paired]
    _ = evolved.density length position := evolved.density_observedAmplitude length position
    _ = p.background D v length position t := by
      simp only [density, evolved, background, ContinuousMap.coe_mk, max_eq_left time]
      apply tsum_congr
      intro k
      congr 1
      ring

set_option maxHeartbeats 600000 in
/-- Concentration at the fixed grain equals the background plus its entire self-response. -/
theorem fieldProfile_at_source (p : Profile) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) :
    (p.fieldProfile D diffusion v length position time Q continuous bounded).density length position =
      p.background D v length position t + ∫ u in 0..t, continuumSelfKernel D v length (t-u) * rate u := by
  let initial (k : ℤ) := Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) *
    p.observedAmplitude k * phase length k position
  let emitted (k : ℤ) := sourceCoefficient D v length position k rate t * phase length k position / (length : ℂ)
  have initial_sum : Summable (fun k => ‖initial k‖) := by
    apply p.observedAmplitude_summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    simp only [initial, norm_mul, phase_norm, mul_one]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonneg_of_nonpos time (continuumSymbol_re_nonpositive D v _)
  have emitted_sum : Summable (fun k => ‖emitted k‖) := by
    simpa only [emitted, norm_div, norm_mul, phase_norm, mul_one] using
      (sourceCoefficient_summable_norm D diffusion v length position time Q continuous bounded).div_const ‖(length : ℂ)‖
  have split (k : ℤ) : (p.fieldProfile D diffusion v length position time Q continuous bounded).amplitude k *
      phase length k position = initial k + emitted k := by
    change (Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) *
      ((length : ℂ) * p.observedAmplitude k) + sourceCoefficient D v length position k rate t) /
      (length : ℂ) * phase length k position = _
    dsimp [initial, emitted]
    field_simp [Complex.ofReal_ne_zero.mpr length.property.ne']
  simp only [density, split, Complex.add_re]
  have initial_real : Summable (fun k => (initial k).re) := Complex.reCLM.summable initial_sum.of_norm
  have emitted_real : Summable (fun k => (emitted k).re) := Complex.reCLM.summable emitted_sum.of_norm
  rw [initial_real.tsum_add emitted_real]
  dsimp only [initial]
  rw [p.background_observedAmplitude D v length position time]
  congr 1
  have real_sum : (∑' k, emitted k).re = ∑' k, (emitted k).re := Complex.reCLM.map_tsum emitted_sum.of_norm
  rw [← real_sum]
  simp only [emitted, tsum_div_const]
  exact sourceCoefficient_at_source D diffusion v length position time Q continuous bounded

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient_at_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient_at_source

/-- info: 'Navier.Semantics.FourierBackground.Profile.background_observedAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.background_observedAmplitude

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile_at_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile_at_source
