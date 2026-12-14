import Navier.Semantics.ContinuumDynamics
import Navier.Semantics.ContinuumField
import Navier.Semantics.SmoothFourierTest
import Navier.Semantics.VolterraProbeObservation

/-! Weak diffusion-advection balance for the constructed spatial concentration. -/

namespace Navier.Semantics.FourierBackground.Test

open Set MeasureTheory CyclicTransport VolterraDiffusion
open scoped NNReal

noncomputable section

private theorem integral_tsum_bounded {f : ℤ → ℝ → ℝ} {t : ℝ} (time : 0 ≤ t)
    (continuous : ∀ k, ContinuousOn (f k) (Icc 0 t)) {bound : ℤ → ℝ}
    (summable : Summable bound) (bounded : ∀ k u, u ∈ Icc 0 t → ‖f k u‖ ≤ bound k) :
    (∑' k, ∫ u in 0..t, f k u) = ∫ u in 0..t, ∑' k, f k u := by
  have integrable (k : ℤ) : IntervalIntegrable (f k) volume 0 t :=
    ((continuous k).mono (uIcc_subset_Icc ⟨le_rfl, time⟩ ⟨time, le_rfl⟩)).intervalIntegrable
  have norms : Summable (fun k => ∫ u in 0..t, ‖f k u‖) := by
    apply (summable.mul_left t).of_nonneg_of_le
      (fun _ => intervalIntegral.integral_nonneg time (fun _ _ => norm_nonneg _))
    intro k
    have estimate := intervalIntegral.integral_mono_on time (integrable k).norm
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => bound k) volume 0 t) (bounded k)
    simpa using estimate
  simp only [intervalIntegral.integral_of_le time] at norms ⊢
  exact integral_tsum_of_summable_integral_norm
    (fun k => (intervalIntegrable_iff_integrableOn_Ioc_of_le time).mp (integrable k)) norms

variable (p : Test) (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
  (initial : ℤ → ℂ) {rate : ℝ → ℝ} (T Q C : ℝ≥0)
  (initial_bound : ∀ k, ‖initial k‖ ≤ C)
  (continuous : ContinuousOn rate (Icc 0 (T : ℝ)))
  (bounded : ∀ u ∈ Icc 0 (T : ℝ), |rate u| ≤ Q)

include continuous in
private theorem coefficient_mode_derivative (k : ℤ) {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    HasDerivWithinAt
      (fun u => (p.amplitude k * star (fieldCoefficient D v length position k (initial k) rate u)).re)
      (((p.generator D v length).amplitude k * star (fieldCoefficient D v length position k (initial k) rate t)).re +
        rate t * (p.amplitude k * phase length k position).re) (Icc 0 (T : ℝ)) t := by
  have coefficient := fieldCoefficient_derivative D v length position k (initial k) continuous time
  have conjugate := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t coefficient
  have real_part := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (conjugate.const_mul (p.amplitude k))
  have derivative : HasDerivWithinAt
      (fun u => (p.amplitude k * star (fieldCoefficient D v length position k (initial k) rate u)).re)
      ((p.amplitude k * star (continuumSymbol D v (waveNumber length k) *
        fieldCoefficient D v length position k (initial k) rate t + (rate t : ℂ) * star (phase length k position))).re)
      (Icc 0 (T : ℝ)) t := real_part
  apply derivative.congr_deriv
  rw [p.generator_amplitude]
  simp [Complex.mul_re, Complex.mul_im]
  ring

include initial_bound continuous bounded in
theorem observe_field_continuous (probe : Profile) :
    ContinuousOn (fun t => probe.observe (fun k => fieldCoefficient D v length position k (initial k) rate t))
      (Icc 0 (T : ℝ)) := by
  apply continuousOn_tsum (fun k => Complex.continuous_re.comp_continuousOn
    (((fieldCoefficient_continuous D v length position k (initial k) continuous).star).const_mul
      (probe.amplitude k))) (probe.summable_norm.mul_right ((C : ℝ) + T * Q))
  intro k t ht
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left
    ((fieldCoefficient_bound D v length position k (initial k) rate T Q bounded ht).trans
      (add_le_add (initial_bound k) le_rfl)) (norm_nonneg _)

include initial_bound continuous bounded in
theorem observe_field_balance {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    p.toProfile.observe (fun k => fieldCoefficient D v length position k (initial k) rate t) =
      p.toProfile.observe initial + ∫ u in 0..t,
        (p.generator D v length).observe (fun k => fieldCoefficient D v length position k (initial k) rate u) +
          rate u * p.toProfile.density length position := by
  let f (k : ℤ) (u : ℝ) :=
    (p.amplitude k * star (fieldCoefficient D v length position k (initial k) rate u)).re
  let g (k : ℤ) (u : ℝ) :=
    ((p.generator D v length).amplitude k * star (fieldCoefficient D v length position k (initial k) rate u)).re +
      rate u * (p.amplitude k * phase length k position).re
  let M : ℝ := C + T * Q
  let B (k : ℤ) := ‖(p.generator D v length).amplitude k‖ * M + (Q : ℝ) * ‖p.amplitude k‖
  have coefficient_bound (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) (k : ℤ) :
      ‖fieldCoefficient D v length position k (initial k) rate u‖ ≤ M :=
    (fieldCoefficient_bound D v length position k (initial k) rate T Q bounded hu).trans
      (add_le_add (initial_bound k) le_rfl)
  have fc (k : ℤ) : ContinuousOn (f k) (Icc 0 (T : ℝ)) :=
    Complex.continuous_re.comp_continuousOn
      (((fieldCoefficient_continuous D v length position k (initial k) continuous).star).const_mul _)
  have gc (k : ℤ) : ContinuousOn (g k) (Icc 0 (T : ℝ)) :=
    (Complex.continuous_re.comp_continuousOn
      (((fieldCoefficient_continuous D v length position k (initial k) continuous).star).const_mul _)).add
      (continuous.mul_const _)
  have Bs : Summable B := ((p.generator D v length).summable_norm.mul_right M).add
    (p.summable_norm.mul_left (Q : ℝ))
  have gb (k : ℤ) (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : ‖g k u‖ ≤ B k := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (coefficient_bound u hu k) (norm_nonneg _)
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (bounded u hu) ((Complex.abs_re_le_norm _).trans_eq (by simp))
        (norm_nonneg _) Q.coe_nonneg
  have identity (k : ℤ) : (∫ u in 0..t, g k u) = f k t - (p.amplitude k * star (initial k)).re := by
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le time.1
      ((fc k).mono (Icc_subset_Icc le_rfl time.2))
      (fun u hu => (p.coefficient_mode_derivative D v length position initial T continuous k
        ⟨hu.1.le, hu.2.le.trans time.2⟩).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le time.2)))
      (((gc k).mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time)).intervalIntegrable)
    simpa only [f, fieldCoefficient_zero] using eq
  have exchange := integral_tsum_bounded time.1
    (fun k => (gc k).mono (Icc_subset_Icc le_rfl time.2)) Bs
    (fun k u hu => gb k u ⟨hu.1, hu.2.trans time.2⟩)
  have initial_sum := p.toProfile.observe_summable initial_bound
  have final_sum := p.toProfile.observe_summable (coefficient_bound t time)
  simp_rw [identity] at exchange
  rw [final_sum.tsum_sub initial_sum] at exchange
  have rhs (u : ℝ) (hu : u ∈ Icc 0 t) : (∑' k, g k u) =
      (p.generator D v length).observe (fun k => fieldCoefficient D v length position k (initial k) rate u) +
        rate u * p.toProfile.density length position := by
    dsimp only [g]
    rw [((p.generator D v length).observe_summable (coefficient_bound u ⟨hu.1, hu.2.trans time.2⟩)).tsum_add
      ((p.toProfile.density_summable length position).mul_left (rate u)), tsum_mul_left]
    rfl
  rw [intervalIntegral.integral_congr (fun u hu => rhs u (by simpa [uIcc_of_le time.1] using hu))] at exchange
  change p.toProfile.observe (fun k => fieldCoefficient D v length position k (initial k) rate t) -
    p.toProfile.observe initial = _ at exchange
  linarith

include initial_bound continuous bounded in
theorem observe_field_derivative {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    HasDerivWithinAt
      (fun u => p.toProfile.observe (fun k => fieldCoefficient D v length position k (initial k) rate u))
      ((p.generator D v length).observe (fun k => fieldCoefficient D v length position k (initial k) rate t) +
        rate t * p.toProfile.density length position) (Icc 0 (T : ℝ)) t := by
  let rhs (u : ℝ) := (p.generator D v length).observe
    (fun k => fieldCoefficient D v length position k (initial k) rate u) + rate u * p.toProfile.density length position
  have cont : ContinuousOn rhs (Icc 0 (T : ℝ)) :=
    (observe_field_continuous D v length position initial T Q C initial_bound continuous bounded
      (p.generator D v length)).add (continuous.mul_const _)
  have : Fact (t ∈ Icc 0 (T : ℝ)) := ⟨time⟩
  have primitive : HasDerivWithinAt (fun s => ∫ u in 0..s, rhs u) (rhs t) (Icc 0 (T : ℝ)) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
    ((cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time)).intervalIntegrable)
    (cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cont t time)
  exact (primitive.const_add (p.toProfile.observe initial)).congr_of_mem
    (fun u hu => p.observe_field_balance D v length position initial T Q C initial_bound continuous bounded hu) time

end
end Navier.Semantics.FourierBackground.Test

namespace Navier.Semantics.FourierBackground

open Set MeasureTheory CyclicTransport
open scoped NNReal

noncomputable section

/-- Derivatives are taken within the admitted horizon; endpoint extension has no physical meaning. -/
def WeakBalance (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    (T : ℝ≥0) (rate : ℝ → ℝ) (field : Icc (0 : ℝ) (T : ℝ) → Profile) : Prop :=
  ∀ test : ℝ → ℝ, Function.Periodic test (length : ℝ) → ContDiff ℝ 4 test →
    ∀ t : Icc (0 : ℝ) (T : ℝ),
    HasDerivWithinAt
      (IccExtend T.coe_nonneg (fun u => ∫ x in 0..(length : ℝ), test x * (field u).density length x))
      ((∫ x in 0..(length : ℝ),
        ((D : ℝ) * deriv (deriv test) x + v * deriv test x) *
          (field t).density length x) + rate t * test position) (Icc 0 (T : ℝ)) t

theorem weakBalance_of_coefficients (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (initial : ℤ → ℂ) {rate : ℝ → ℝ} (T Q C : ℝ≥0)
    (initial_bound : ∀ k, ‖initial k‖ ≤ C)
    (continuous : ContinuousOn rate (Icc 0 (T : ℝ)))
    (bounded : ∀ u ∈ Icc 0 (T : ℝ), |rate u| ≤ Q)
    (field : Icc (0 : ℝ) (T : ℝ) → Profile)
    (coefficients : ∀ t k,
      (∫ x in 0..(length : ℝ), ((field t).density length x : ℂ) * star (phase length k x)) =
        fieldCoefficient D v length position k (initial k) rate t) :
    WeakBalance D v length position T rate field := by
  have observation (probe : Profile) (t : Icc (0 : ℝ) (T : ℝ)) :
      (∫ x in 0..(length : ℝ), probe.density length x * (field t).density length x) =
        probe.observe (fun k => fieldCoefficient D v length position k (initial k) rate t) := by
    rw [Profile.integral_eq_observe_coefficient]
    simp only [coefficients]
  intro f periodic smooth
  obtain ⟨test, representation⟩ := exists_test_of_contDiff_periodic length.property periodic smooth
  rw [← representation]
  intro t
  have derivative := test.observe_field_derivative D v length position initial T Q C
    initial_bound continuous bounded t.property
  have rhs : (test.generator D v length).observe
      (fun k => fieldCoefficient D v length position k (initial k) rate t) +
        rate t * test.toProfile.density length position =
      (∫ x in 0..(length : ℝ),
        ((D : ℝ) * deriv (deriv (test.toProfile.density length)) x + v * deriv (test.toProfile.density length) x) *
          (field t).density length x) + rate t * test.toProfile.density length position := by
    rw [← observation (test.generator D v length) t]
    simp only [test.generator_density]
  exact (derivative.congr_deriv rhs).congr_of_mem (fun u hu => by
    rw [IccExtend_of_mem T.coe_nonneg _ hu]
    exact observation test.toProfile ⟨u, hu⟩) t.property

end
end Navier.Semantics.FourierBackground

/-- info: 'Navier.Semantics.FourierBackground.Test.observe_field_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.observe_field_continuous

/-- info: 'Navier.Semantics.FourierBackground.Test.observe_field_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.observe_field_balance

/-- info: 'Navier.Semantics.FourierBackground.Test.observe_field_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.observe_field_derivative

/-- info: 'Navier.Semantics.FourierBackground.WeakBalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.WeakBalance

/-- info: 'Navier.Semantics.FourierBackground.weakBalance_of_coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.weakBalance_of_coefficients
