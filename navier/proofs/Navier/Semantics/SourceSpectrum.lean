import Navier.Semantics.VolterraFieldObservation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Diffusion makes the emitted amount spectrum absolutely summable in one dimension. -/

namespace Navier.Semantics.CyclicTransport

open Set MeasureTheory
open scoped NNReal

noncomputable section

private theorem decay_integral {a : ℝ} (positive : 0 < a) (t : ℝ) :
    (∫ u in 0..t, Real.exp (-a * (t - u))) ≤ 1 / a := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => Real.exp (-a * u)) t]
  simp only [sub_self, sub_zero]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr positive.ne'), integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  have eq : (-a)⁻¹ * (Real.exp (-a * t) - 1) = (1 - Real.exp (-a * t)) / a := by
    field_simp
    ring
  rw [eq]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * t)]) positive.le

theorem sourceCoefficient_integral_norm_bound (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ) {k : ℤ} (mode : k ≠ 0)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) :
    (∫ u in 0..t, ‖(rate u : ℂ) * sourceMultiplier D v length position k (t-u)‖) ≤
      (Q : ℝ) / ((D : ℝ) * waveNumber length k ^ 2) := by
  have frequency : waveNumber length k ≠ 0 := by
    unfold waveNumber
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr mode)) length.property.ne'
  have positive : 0 < (D : ℝ) * waveNumber length k ^ 2 :=
    mul_pos diffusion (sq_pos_of_ne_zero frequency)
  have rate_continuous : ContinuousOn rate (uIcc 0 t) := by simpa [uIcc_of_le time] using continuous
  have integrable := sourceCoefficient_integrable D v length position k rate_continuous
  have majorant : (∫ u in 0..t, ‖(rate u : ℂ) * sourceMultiplier D v length position k (t-u)‖) ≤
      ∫ u in 0..t, (Q : ℝ) * Real.exp (-((D : ℝ) * waveNumber length k ^ 2) * (t-u)) := by
    apply intervalIntegral.integral_mono_on time integrable.norm (by apply Continuous.intervalIntegrable; fun_prop)
    intro u hu
    rw [norm_mul, sourceMultiplier, norm_mul, norm_star, phase_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have exponent : (((t-u : ℝ) : ℂ) * continuumSymbol D v (waveNumber length k)).re =
        -((D : ℝ) * waveNumber length k ^ 2) * (t-u) := by
      simp [continuumSymbol]
      ring
    rw [exponent]
    exact mul_le_mul_of_nonneg_right (bounded u hu) (Real.exp_pos _).le
  rw [intervalIntegral.integral_const_mul] at majorant
  exact majorant.trans (by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (decay_integral positive t) Q.coe_nonneg)

theorem sourceCoefficient_summable_integral_norm (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) :
    Summable (fun k => ∫ u in 0..t,
      ‖(rate u : ℂ) * sourceMultiplier D v length position k (t-u)‖) := by
  have powers : Summable (fun k : ℤ => 1 / (k : ℝ)^2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  have majorant := powers.mul_left ((Q : ℝ) / ((D : ℝ) * (2 * Real.pi / (length : ℝ))^2))
  have zero : Summable (fun k : ℤ => if k = 0 then
      (∫ u in 0..t, ‖(rate u : ℂ) * sourceMultiplier D v length position 0 (t-u)‖) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro k hk
      simp only [Finset.mem_singleton] at hk
      simp [hk])
  apply (zero.add majorant).of_nonneg_of_le (fun _ =>
    intervalIntegral.integral_nonneg time (fun _ _ => norm_nonneg _))
  intro k
  by_cases mode : k = 0
  · simp [mode]
  · simp only [if_neg mode, zero_add]
    apply (sourceCoefficient_integral_norm_bound D diffusion v length position mode time Q continuous bounded).trans_eq
    unfold waveNumber
    field_simp

theorem sourceCoefficient_diffusion_bound (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ) {k : ℤ} (mode : k ≠ 0)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) :
    ‖sourceCoefficient D v length position k rate t‖ ≤
      (Q : ℝ) / ((D : ℝ) * waveNumber length k ^ 2) :=
  (intervalIntegral.norm_integral_le_integral_norm (μ := volume) time).trans
    (sourceCoefficient_integral_norm_bound D diffusion v length position mode time Q continuous bounded)

theorem sourceCoefficient_summable_norm (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) :
    Summable (fun k => ‖sourceCoefficient D v length position k rate t‖) :=
  (sourceCoefficient_summable_integral_norm D diffusion v length position time Q continuous bounded).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => intervalIntegral.norm_integral_le_integral_norm time)

theorem fieldCoefficient_summable_norm (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    (initial : ℤ → ℂ) (summable : Summable (fun k => ‖initial k‖))
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) :
    Summable (fun k => ‖fieldCoefficient D v length position k (initial k) rate t‖) := by
  apply (summable.add (sourceCoefficient_summable_norm D diffusion v length position time Q
    continuous bounded)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply add_le_add_left
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonneg_of_nonpos time (continuumSymbol_re_nonpositive D v _)

theorem continuumSymbol_neg (D : ℝ≥0) (v ω : ℝ) :
    continuumSymbol D v (-ω) = star (continuumSymbol D v ω) := by
  apply Complex.ext <;> simp [continuumSymbol]

theorem sourceMultiplier_neg (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (t : ℝ) :
    sourceMultiplier D v length position (-k) t = star (sourceMultiplier D v length position k t) := by
  have frequency : waveNumber length (-k) = -waveNumber length k := by
    dsimp [waveNumber]
    push_cast
    ring
  simp only [sourceMultiplier, phase_neg, frequency, continuumSymbol_neg,
    Complex.star_def, map_mul, starRingEnd_self_apply]
  congr 1
  rw [← Complex.exp_conj]
  simp

theorem sourceCoefficient_neg (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (rate : ℝ → ℝ) (t : ℝ) :
    sourceCoefficient D v length position (-k) rate t = star (sourceCoefficient D v length position k rate t) := by
  simp only [sourceCoefficient, sourceMultiplier_neg]
  rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro u _
  simp

theorem fieldCoefficient_neg (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℤ → ℂ) (reality : ∀ j, initial (-j) = star (initial j))
    (rate : ℝ → ℝ) (t : ℝ) :
    fieldCoefficient D v length position (-k) (initial (-k)) rate t =
      star (fieldCoefficient D v length position k (initial k) rate t) := by
  have frequency : waveNumber length (-k) = -waveNumber length k := by
    dsimp [waveNumber]
    push_cast
    ring
  simp only [fieldCoefficient, sourceCoefficient_neg, reality, frequency, continuumSymbol_neg,
    Complex.star_def, map_add, map_mul]
  congr 2
  rw [← Complex.exp_conj]
  simp

end
end Navier.Semantics.CyclicTransport

namespace Navier.Semantics.FourierBackground.Profile

open CyclicTransport Set
open scoped NNReal

noncomputable section

/-- Unit cross-section concentration reconstructed from the original amount coefficients. -/
def fieldProfile (p : Profile) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) : Profile where
  amplitude k := fieldCoefficient D v length position k
    ((length : ℂ) * p.observedAmplitude k) rate t / (length : ℂ)
  summable_norm := by
    have initial := p.observedAmplitude_summable_norm.mul_left ‖(length : ℂ)‖
    simp only [← norm_mul] at initial
    have field := fieldCoefficient_summable_norm D diffusion v length position _ initial time Q continuous bounded
    simpa only [norm_div] using field.div_const ‖(length : ℂ)‖

theorem fieldProfile_observedAmplitude (p : Profile) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 t))
    (bounded : ∀ u ∈ Icc 0 t, |rate u| ≤ Q) (k : ℤ) :
    (p.fieldProfile D diffusion v length position time Q continuous bounded).observedAmplitude k =
      fieldCoefficient D v length position k ((length : ℂ) * p.observedAmplitude k) rate t / (length : ℂ) := by
  have reality (j : ℤ) : (length : ℂ) * p.observedAmplitude (-j) =
      star ((length : ℂ) * p.observedAmplitude j) := by simp [p.observedAmplitude_neg]
  change (fieldCoefficient D v length position k ((length : ℂ) * p.observedAmplitude k) rate t / (length : ℂ) +
    star (fieldCoefficient D v length position (-k) ((length : ℂ) * p.observedAmplitude (-k)) rate t / (length : ℂ))) / 2 = _
  rw [fieldCoefficient_neg D v length position k (fun j => (length : ℂ) * p.observedAmplitude j) reality]
  simp only [Complex.star_def, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient_diffusion_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient_diffusion_bound

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient_summable_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient_summable_norm

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_summable_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_summable_norm

/-- info: 'Navier.Semantics.CyclicTransport.continuumSymbol_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSymbol_neg

/-- info: 'Navier.Semantics.CyclicTransport.sourceMultiplier_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceMultiplier_neg

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient_neg

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_neg

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile_observedAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile_observedAmplitude

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient_integral_norm_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient_integral_norm_bound

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient_summable_integral_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient_summable_integral_norm
