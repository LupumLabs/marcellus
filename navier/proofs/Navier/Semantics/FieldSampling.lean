import Navier.Semantics.CoupledCorrection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Sampled signed field errors under the exact periodic flow. -/

namespace Navier.Semantics.FieldSampling

open Finset AmountComparison HybridModel
open scoped NNReal

noncomputable section

variable {cells : ℕ}

def evolve (c : Coefficients) (t : ℝ) (r : Field cells) : Field cells :=
  NormedSpace.exp (t • generator cells c) r

theorem evolve_zero (c : Coefficients) (r : Field cells) : evolve c 0 r = r := by
  simp [evolve]

theorem evolve_nonnegative (c : Coefficients) {t : ℝ} (ht : 0 ≤ t)
    (r : Field cells) (hr : ∀ j, 0 ≤ r j) : ∀ j, 0 ≤ evolve c t r j :=
  flow_nonnegative cells c ⟨t, ht⟩ r hr

theorem evolve_amount (c : Coefficients) {t : ℝ} (ht : 0 ≤ t) (r : Field cells) :
    amount (evolve c t r) ≤ amount r :=
  CoupledAmount.field_flow_amount c ⟨t, ht⟩ r

theorem evolve_constant (c : Coefficients) (t v : ℝ) :
    evolve c t (fun _ : Fin cells => v) = fun _ => v := by
  let operator := t • generator cells c
  let evaluation : (Field cells →L[ℝ] Field cells) →L[ℝ] Field cells :=
    ContinuousLinearMap.apply ℝ (Field cells) (fun _ : Fin cells => v)
  have zero : operator (fun _ => v) = 0 := by
    ext j
    change t * generator cells c (fun _ => v) j = 0
    rw [generator_apply]
    ring
  have powers (k : ℕ) : evaluation (operator ^ (k + 1)) = 0 := by
    change (operator ^ (k + 1)) (fun _ => v) = 0
    rw [pow_succ, mul_apply_eq_comp, zero, map_zero]
  change evaluation (NormedSpace.exp operator) = _
  rw [NormedSpace.exp_eq_tsum ℝ, evaluation.map_tsum (NormedSpace.expSeries_summable' operator)]
  rw [tsum_eq_single 0]
  · simp [evaluation]
  · intro k nonzero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    rw [map_smul, powers]
    simp

/-- The finite-function norm is the maximum absolute cell amount. -/
theorem evolve_norm (c : Coefficients) {t : ℝ} (ht : 0 ≤ t) (r : Field cells) :
    ‖evolve c t r‖ ≤ ‖r‖ := by
  have component (j : Fin cells) : |r j| ≤ ‖r‖ := norm_le_pi_norm r j
  have upper := evolve_nonnegative c ht ((fun _ => ‖r‖) - r)
    (fun j => sub_nonneg.mpr ((le_abs_self _).trans (component j)))
  have lower := evolve_nonnegative c ht ((fun _ => ‖r‖) + r)
    (fun j => by
      change 0 ≤ ‖r‖ + r j
      linarith [neg_le_abs (r j), component j])
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg r)).mpr
  intro j
  have up := upper j
  have lo := lower j
  change 0 ≤ (NormedSpace.exp (t • generator cells c)) ((fun _ => ‖r‖) - r) j at up
  change 0 ≤ (NormedSpace.exp (t • generator cells c)) ((fun _ => ‖r‖) + r) j at lo
  rw [map_sub] at up
  rw [map_add] at lo
  change 0 ≤ evolve c t (fun _ => ‖r‖) j - evolve c t r j at up
  change 0 ≤ evolve c t (fun _ => ‖r‖) j + evolve c t r j at lo
  rw [evolve_constant] at up lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem evolve_generator (c : Coefficients) (t : ℝ) (r : Field cells) :
    generator cells c (evolve c t r) = evolve c t (generator cells c r) := by
  have commute := ((Commute.refl (generator cells c)).smul_right t).exp_right.eq
  exact congrArg (fun operator : Field cells →L[ℝ] Field cells => operator r) commute

def sample (w r : Field cells) : ℝ := ∑ j, w j * r j

def sampleLinear (w : Field cells) : Field cells →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := sample w
    map_add' a b := by simp [sample, mul_add, Finset.sum_add_distrib]
    map_smul' a b := by simp [sample, Finset.mul_sum, mul_left_comm] }

@[simp] theorem sampleLinear_apply (w r : Field cells) : sampleLinear w r = sample w r := rfl

theorem sample_amount (w r : Field cells) : |sample w r| ≤ ‖w‖ * amount r := by
  apply (abs_sum_le_sum_abs _ _).trans
  change (∑ j, |w j * r j|) ≤ ‖w‖ * ∑ j, |r j|
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w j) (abs_nonneg _)

theorem sample_norm {w : Field cells} (nonneg : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1)
    (r : Field cells) : |sample w r| ≤ ‖r‖ := by
  calc
    _ ≤ ∑ j, |w j * r j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * ‖r‖ := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (nonneg j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm r j) (nonneg j)
    _ = _ := by rw [← sum_mul, total, one_mul]

theorem sample_derivative (c : Coefficients) (w r : Field cells) (t : ℝ) :
    HasDerivAt (fun u => sample w (evolve c u r))
      (sample w (evolve c t (generator cells c r))) t := by
  have derivative := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (CoupledAmount.field_exponential_derivative c r t j).const_mul (w j)
  rw [← evolve_generator]
  simpa only [sample, evolve] using derivative

theorem sample_continuous (c : Coefficients) (w r : Field cells) :
    Continuous (fun t => sample w (evolve c t r)) :=
  continuous_iff_continuousAt.mpr fun t => (sample_derivative c w r t).continuousAt

def accumulated (c : Coefficients) (w r : Field cells) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, |sample w (evolve c u r)|

theorem accumulated_derivative (c : Coefficients) (w r : Field cells) (t : ℝ) :
    HasDerivAt (accumulated c w r) |sample w (evolve c t r)| t := by
  have continuous := (sample_continuous c w r).abs
  exact intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable 0 t)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

theorem accumulated_continuous (c : Coefficients) (w r : Field cells) :
    Continuous (accumulated c w r) :=
  continuous_iff_continuousAt.mpr fun t => (accumulated_derivative c w r t).continuousAt

def integralEnvelope (c : Coefficients) (w r : Field cells) (h : ℝ) : ℝ :=
  min (h * ‖w‖ * amount r) (h * |sample w r| + h ^ 2 / 2 * ‖generator cells c r‖)

theorem sample_evolve_amount (c : Coefficients) (w r : Field cells) {t : ℝ} (ht : 0 ≤ t) :
    |sample w (evolve c t r)| ≤ ‖w‖ * amount r :=
  (sample_amount _ _).trans (mul_le_mul_of_nonneg_left (evolve_amount c ht r) (norm_nonneg w))

theorem sample_evolve_affine (c : Coefficients) {w : Field cells}
    (nonneg : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1)
    (r : Field cells) {t : ℝ} (ht : 0 ≤ t) :
    |sample w (evolve c t r)| ≤ |sample w r| + t * ‖generator cells c r‖ := by
  have change_bound := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (fun u _ => (sample_derivative c w r u).hasDerivWithinAt)
    (fun u hu => (sample_norm nonneg total _).trans (evolve_norm c hu.1 _)) t ⟨ht, le_rfl⟩
  rw [evolve_zero, Real.norm_eq_abs, sub_zero] at change_bound
  have split : sample w (evolve c t r) =
      sample w r + (sample w (evolve c t r) - sample w r) := by ring
  calc
    _ = |sample w r + (sample w (evolve c t r) - sample w r)| := congrArg abs split
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The affine envelope retains cancellation in the initial signed sample. -/
theorem sample_integral_bound (c : Coefficients) {w : Field cells}
    (nonneg : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1)
    (r : Field cells) {h : ℝ} (duration : 0 ≤ h) :
    accumulated c w r h ≤ integralEnvelope c w r h := by
  have integrable : IntervalIntegrable (fun t => |sample w (evolve c t r)|)
      MeasureTheory.volume 0 h := (sample_continuous c w r).abs.intervalIntegrable 0 h
  dsimp only [accumulated, integralEnvelope]
  apply le_min
  · have bound := intervalIntegral.integral_mono_on duration integrable
      (continuous_const.intervalIntegrable 0 h)
      (fun t ht => sample_evolve_amount c w r ht.1)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc] using bound
  · have envelope : Continuous (fun t : ℝ => |sample w r| + t * ‖generator cells c r‖) :=
      continuous_const.add (continuous_id.mul_const _)
    have bound := intervalIntegral.integral_mono_on duration integrable
      (envelope.intervalIntegrable 0 h)
      (fun t ht => sample_evolve_affine c nonneg total r ht.1)
    calc
      _ ≤ _ := bound
      _ = _ := by
        have constant : IntervalIntegrable (fun _ : ℝ => |sample w r|) MeasureTheory.volume 0 h :=
          continuous_const.intervalIntegrable 0 h
        have linear : IntervalIntegrable (fun t : ℝ => t * ‖generator cells c r‖)
            MeasureTheory.volume 0 h := (continuous_id.mul_const _).intervalIntegrable 0 h
        rw [intervalIntegral.integral_add constant linear,
          intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
        simp [smul_eq_mul]

end
end Navier.Semantics.FieldSampling

/-- info: 'Navier.Semantics.FieldSampling.evolve_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.evolve_constant

/-- info: 'Navier.Semantics.FieldSampling.evolve_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.evolve_norm

/-- info: 'Navier.Semantics.FieldSampling.evolve_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.evolve_generator

/-- info: 'Navier.Semantics.FieldSampling.sample_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.sample_derivative

/-- info: 'Navier.Semantics.FieldSampling.accumulated_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.accumulated_derivative

/-- info: 'Navier.Semantics.FieldSampling.sample_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.sample_integral_bound

/-- info: 'Navier.Semantics.FieldSampling.sampleLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.sampleLinear

/-- info: 'Navier.Semantics.FieldSampling.sampleLinear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldSampling.sampleLinear_apply
