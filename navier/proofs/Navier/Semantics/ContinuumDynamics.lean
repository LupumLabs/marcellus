import Navier.Semantics.VolterraFieldObservation

/-! Evolution of the actual continuum amount coefficients, including the constant mode. -/

namespace Navier.Semantics.CyclicTransport

open Set MeasureTheory
open scoped NNReal

noncomputable section

private theorem fieldCoefficient_factored (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℂ) (rate : ℝ → ℝ) (t : ℝ) :
    fieldCoefficient D v length position k initial rate t =
      Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) *
        (initial + ∫ u in 0..t, Complex.exp (((-u : ℝ) : ℂ) * continuumSymbol D v (waveNumber length k)) *
          (rate u : ℂ) * star (phase length k position)) := by
  rw [fieldCoefficient, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [sourceMultiplier]
  have exponent : ((t-u : ℝ) : ℂ) * continuumSymbol D v (waveNumber length k) =
      (t : ℂ) * continuumSymbol D v (waveNumber length k) +
        ((-u : ℝ) : ℂ) * continuumSymbol D v (waveNumber length k) := by push_cast; ring
  rw [exponent, Complex.exp_add]
  ring

theorem fieldCoefficient_derivative (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℂ) {rate : ℝ → ℝ} {T : ℝ}
    (continuous : ContinuousOn rate (Icc 0 T)) {t : ℝ} (time : t ∈ Icc 0 T) :
    HasDerivWithinAt (fieldCoefficient D v length position k initial rate)
      (continuumSymbol D v (waveNumber length k) * fieldCoefficient D v length position k initial rate t +
        (rate t : ℂ) * star (phase length k position)) (Icc 0 T) t := by
  let z := continuumSymbol D v (waveNumber length k)
  let transformed (u : ℝ) := Complex.exp (((-u : ℝ) : ℂ) * z) * (rate u : ℂ) * star (phase length k position)
  have cont : ContinuousOn transformed (Icc 0 T) := by
    apply ContinuousOn.mul_const
    exact (by fun_prop : Continuous (fun u : ℝ => Complex.exp (((-u : ℝ) : ℂ) * z))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn continuous)
  have : Fact (t ∈ Icc 0 T) := ⟨time⟩
  have primitive : HasDerivWithinAt (fun s => ∫ u in 0..s, transformed u) (transformed t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((cont.mono (uIcc_subset_Icc ⟨le_rfl, time.1.trans time.2⟩ time)).intervalIntegrable)
      (cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cont t time)
  have exponential : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z))
      (Complex.exp ((t : ℂ) * z) * z) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const z).cexp (x := t)
  have derivative := exponential.hasDerivWithinAt.mul (primitive.const_add initial)
  have cancel : Complex.exp ((t : ℂ) * z) * Complex.exp (((-t : ℝ) : ℂ) * z) = 1 := by
    rw [← Complex.exp_add]
    simp
  have result : Complex.exp ((t : ℂ) * z) * z * (initial + ∫ u in 0..t, transformed u) +
      Complex.exp ((t : ℂ) * z) * transformed t =
      z * fieldCoefficient D v length position k initial rate t + (rate t : ℂ) * star (phase length k position) := by
    rw [fieldCoefficient_factored]
    change _ = z * (Complex.exp ((t : ℂ) * z) * (initial + ∫ u in 0..t, transformed u)) + _
    dsimp only [transformed]
    linear_combination (rate t : ℂ) * star (phase length k position) * cancel
  exact (derivative.congr_deriv result).congr_of_mem
    (fun u _ => fieldCoefficient_factored D v length position k initial rate u) time

theorem fieldCoefficient_continuous (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℂ) {rate : ℝ → ℝ} {T : ℝ}
    (continuous : ContinuousOn rate (Icc 0 T)) :
    ContinuousOn (fieldCoefficient D v length position k initial rate) (Icc 0 T) :=
  HasDerivWithinAt.continuousOn (fun _ time => fieldCoefficient_derivative D v length position k initial continuous time)

theorem fieldCoefficient_balance (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℂ) {rate : ℝ → ℝ} {t : ℝ}
    (time : 0 ≤ t) (continuous : ContinuousOn rate (Icc 0 t)) :
    fieldCoefficient D v length position k initial rate t = initial +
      ∫ u in 0..t, continuumSymbol D v (waveNumber length k) *
        fieldCoefficient D v length position k initial rate u + (rate u : ℂ) * star (phase length k position) := by
  have field_continuous := fieldCoefficient_continuous D v length position k initial continuous
  have integrable := (((field_continuous.const_mul (continuumSymbol D v (waveNumber length k))).add
    ((Complex.continuous_ofReal.comp_continuousOn continuous).mul_const (star (phase length k position)))).mono
      (uIcc_subset_Icc ⟨le_rfl, time⟩ ⟨time, le_rfl⟩)).intervalIntegrable (μ := volume)
  have balance := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le time field_continuous
    (fun u hu => (fieldCoefficient_derivative D v length position k initial continuous ⟨hu.1.le, hu.2.le⟩).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)) integrable
  rw [fieldCoefficient_zero] at balance
  rw [balance]
  ring

end
end Navier.Semantics.CyclicTransport

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_derivative

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_continuous

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_balance
