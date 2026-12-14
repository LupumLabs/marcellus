import Navier.Semantics.TractionCapStationary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Fixed `π/4` moments for the remaining stationary traction families.

Every integral uses the frozen centered probability area. Antiperiodicity is
proved only for the explicit cosine candidate's restoring field. No symmetry
of an unknown graph or velocity is inferred.
-/

namespace Navier.Semantics.TractionCapStationaryFamilyMoments

open Set MeasureTheory TractionCapStationaryMoments

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def phase : ℝ := Real.pi / 4
def phaseCosine (x : Point) : ℝ := Real.cos (x 0 + phase)
def stressProfile (u : ℝ) : ℝ := TractionCapStationary.restoring ![u, 0]
def mixedMomentUpper : ℝ := 201 / 500
def upwardMomentUpper : ℝ := 250000 / 392699

theorem phaseCosine_continuous : Continuous phaseCosine := by unfold phaseCosine; fun_prop

theorem stress_coordinate (x : Point) :
    TractionCapStationary.restoring x = stressProfile (x 0) := by
  rw [TractionCapStationary.restoring_formula, stressProfile, TractionCapStationary.restoring_formula]
  rfl

theorem stressProfile_continuous : Continuous stressProfile := by
  have hr := TractionCapStationary.restoring_continuous
  unfold stressProfile
  fun_prop

theorem stressProfile_add_pi (u : ℝ) : stressProfile (u + Real.pi) = -stressProfile u := by
  simp [stressProfile, TractionCapStationary.restoring_formula,
    TractionCapStationary.graphJacobian, TractionCapStationary.curveSlope, mul_pow]
  ring

private theorem antiperiodic_integral_zero {f : ℝ → ℝ} (hc : Continuous f)
    (ha : ∀ u, f (u + Real.pi) = -f u) :
    (∫ u in (-Real.pi)..Real.pi, f u) = 0 := by
  have shifted := intervalIntegral.integral_comp_add_right (f := f)
    (a := -Real.pi) (b := 0) Real.pi
  simp only [ha, intervalIntegral.integral_neg, neg_add_cancel, zero_add] at shifted
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi)]
  linarith

private theorem periodic_integral_twice {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f Real.pi) (a : ℝ) :
    (∫ u in (-Real.pi)..Real.pi, f u) = 2 * ∫ u in a..a + Real.pi, f u := by
  have split := hp.intervalIntegral_add_eq_add (-Real.pi) 0 hc.intervalIntegrable
  simp only [zero_add, neg_add_cancel] at split
  have shifted := hp.intervalIntegral_add_eq (-Real.pi) a
  simp only [neg_add_cancel] at shifted
  rw [split, shifted]
  ring

theorem phaseCosine_square_mean : (∫ x, phaseCosine x ^ 2 ∂area) = 1 / 2 := by
  change (∫ x : Point, (fun u => Real.cos (u + phase) ^ 2) (x 0) ∂area) = _
  rw [integral_coordinate (f := fun u => Real.cos (u + phase) ^ 2) (by fun_prop) 0,
    intervalIntegral.integral_comp_add_right (fun u => Real.cos u ^ 2), integral_cos_sq]
  simp [Real.cos_add, Real.sin_add, period]
  field_simp

private theorem abs_phase_periodic :
    Function.Periodic (fun u : ℝ => |Real.cos (u + phase)|) Real.pi := by
  intro u
  change |Real.cos (u + Real.pi + phase)| = |Real.cos (u + phase)|
  rw [show u + Real.pi + phase = (u + phase) + Real.pi by ring,
    Real.cos_add_pi, abs_neg]

theorem phaseCosine_abs_mean : (∫ x, |phaseCosine x| ∂area) = 2 / Real.pi := by
  change (∫ x : Point, (fun u => |Real.cos (u + phase)|) (x 0) ∂area) = _
  rw [integral_coordinate (f := fun u => |Real.cos (u + phase)|) (by fun_prop) 0,
    periodic_integral_twice (by fun_prop) abs_phase_periodic (-Real.pi / 2 - phase),
    intervalIntegral.integral_comp_add_right (fun u => |Real.cos u|)]
  have left : -Real.pi / 2 - phase + phase = -(Real.pi / 2) := by ring
  have right : -Real.pi / 2 - phase + Real.pi + phase = Real.pi / 2 := by ring
  rw [left, right]
  have nonnegative : (∫ u in (-(Real.pi / 2))..Real.pi / 2, |Real.cos u|) =
      ∫ u in (-(Real.pi / 2))..Real.pi / 2, Real.cos u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)] at hu
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hu)
  rw [nonnegative, integral_cos]
  simp [period]
  field_simp
  ring

private theorem integral_cos_product (a b : ℝ) :
    (∫ u in a..b, Real.cos u * Real.cos (u + phase)) =
      Real.cos phase * ((Real.cos b * Real.sin b - Real.cos a * Real.sin a + b - a) / 2) -
        Real.sin phase * ((Real.sin b ^ 2 - Real.sin a ^ 2) / 2) := by
  have identity : (fun u : ℝ => Real.cos u * Real.cos (u + phase)) =
      (fun u => Real.cos phase * Real.cos u ^ 2 - Real.sin phase * (Real.sin u * Real.cos u)) := by
    funext u
    rw [Real.cos_add]
    ring
  rw [identity, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun u : ℝ => Real.cos phase * Real.cos u ^ 2)).intervalIntegrable a b)
    ((by fun_prop : Continuous (fun u : ℝ => Real.sin phase * (Real.sin u * Real.cos u))).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_mul_cos₁]

private theorem abs_product_periodic :
    Function.Periodic (fun u : ℝ => |Real.cos u * Real.cos (u + phase)|) Real.pi := by
  intro u
  change |Real.cos (u + Real.pi) * Real.cos (u + Real.pi + phase)| =
    |Real.cos u * Real.cos (u + phase)|
  rw [Real.cos_add_pi, show u + Real.pi + phase = (u + phase) + Real.pi by ring,
    Real.cos_add_pi, neg_mul_neg]

private theorem abs_product_left :
    (∫ u in (-(Real.pi / 2))..phase, |Real.cos u * Real.cos (u + phase)|) =
      ∫ u in (-(Real.pi / 2))..phase, Real.cos u * Real.cos (u + phase) := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by unfold phase; linarith [Real.pi_pos] : -(Real.pi / 2) ≤ phase)] at hu
  rcases hu with ⟨hu0, hu1⟩
  apply abs_of_nonneg
  apply mul_nonneg
  · apply Real.cos_nonneg_of_mem_Icc
    constructor <;> unfold phase at * <;> linarith [Real.pi_pos]
  · apply Real.cos_nonneg_of_mem_Icc
    constructor <;> unfold phase at * <;> linarith [Real.pi_pos]

private theorem abs_product_right :
    (∫ u in phase..Real.pi / 2, |Real.cos u * Real.cos (u + phase)|) =
      -(∫ u in phase..Real.pi / 2, Real.cos u * Real.cos (u + phase)) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by unfold phase; linarith [Real.pi_pos] : phase ≤ Real.pi / 2)] at hu
  rcases hu with ⟨hu0, hu1⟩
  apply abs_of_nonpos
  apply mul_nonpos_of_nonneg_of_nonpos
  · apply Real.cos_nonneg_of_mem_Icc
    constructor <;> unfold phase at * <;> linarith [Real.pi_pos]
  · apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · unfold phase at *
      linarith
    · unfold phase at *
      linarith [Real.pi_pos]

theorem mixed_absolute_moment :
    (∫ x, |Real.cos (x 0) * phaseCosine x| ∂area) =
      Real.sqrt 2 * (1 / 8 + 1 / (2 * Real.pi)) := by
  change (∫ x : Point, (fun u => |Real.cos u * Real.cos (u + phase)|) (x 0) ∂area) = _
  rw [integral_coordinate (f := fun u => |Real.cos u * Real.cos (u + phase)|) (by fun_prop) 0,
    periodic_integral_twice (by fun_prop) abs_product_periodic (-(Real.pi / 2))]
  have endpoint : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
  rw [endpoint, ← intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous (fun u : ℝ => |Real.cos u * Real.cos (u + phase)|)).intervalIntegrable _ phase)
    ((by fun_prop : Continuous (fun u : ℝ => |Real.cos u * Real.cos (u + phase)|)).intervalIntegrable phase _),
    abs_product_left, abs_product_right, integral_cos_product, integral_cos_product]
  simp [phase, period, Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp
  ring

theorem mixed_absolute_moment_le :
    (∫ x, |Real.cos (x 0) * phaseCosine x| ∂area) ≤ mixedMomentUpper := by
  rw [mixed_absolute_moment]
  have root_nonneg := Real.sqrt_nonneg (2 : ℝ)
  have root_square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have root_upper : Real.sqrt 2 ≤ (707107 / 500000 : ℝ) := by nlinarith
  have pi_lower := Real.pi_gt_d6
  have reciprocal : 1 / (2 * Real.pi) ≤ (62500 / 392699 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    linarith
  have first := mul_le_mul_of_nonneg_left reciprocal root_nonneg
  have second := mul_le_mul_of_nonneg_right root_upper
    (by norm_num : 0 ≤ (1 / 8 + 62500 / 392699 : ℝ))
  unfold mixedMomentUpper
  nlinarith

theorem restoring_mean_zero : (∫ x, TractionCapStationary.restoring x ∂area) = 0 := by
  have identity : TractionCapStationary.restoring = fun x : Point => stressProfile (x 0) :=
    funext stress_coordinate
  rw [identity, integral_coordinate stressProfile_continuous 0,
    antiperiodic_integral_zero stressProfile_continuous stressProfile_add_pi]
  ring

theorem restoring_abs_phase_mean_zero :
    (∫ x, TractionCapStationary.restoring x * |phaseCosine x| ∂area) = 0 := by
  have identity : (fun x : Point => TractionCapStationary.restoring x * |phaseCosine x|) =
      (fun x => (fun u => stressProfile u * |Real.cos (u + phase)|) (x 0)) := by
    funext x
    rw [stress_coordinate]
    rfl
  rw [identity, integral_coordinate (f := fun u => stressProfile u * |Real.cos (u + phase)|)
    (by have h := stressProfile_continuous; fun_prop) 0]
  have anti (u : ℝ) : stressProfile (u + Real.pi) * |Real.cos (u + Real.pi + phase)| =
      -(stressProfile u * |Real.cos (u + phase)|) := by
    rw [stressProfile_add_pi, show u + Real.pi + phase = (u + phase) + Real.pi by ring,
      Real.cos_add_pi, abs_neg]
    ring
  rw [antiperiodic_integral_zero (by have h := stressProfile_continuous; fun_prop) anti]
  ring

theorem upward_absolute_moment :
    (∫ x, |TractionCapStationary.restoring x + 1| * |phaseCosine x| ∂area) = 2 / Real.pi := by
  have nonnegative (x : Point) : 0 ≤ TractionCapStationary.restoring x + 1 := by
    have h := TractionCapStationary.restoring_abs_le x
    have hc := Real.abs_cos_le_one (x 0)
    have lower := neg_abs_le (TractionCapStationary.restoring x)
    linarith
  have identity : (fun x : Point => |TractionCapStationary.restoring x + 1| * |phaseCosine x|) =
      (fun x => TractionCapStationary.restoring x * |phaseCosine x| + |phaseCosine x|) := by
    funext x
    rw [abs_of_nonneg (nonnegative x)]
    ring
  have hr := TractionCapStationary.restoring_continuous
  have hp := phaseCosine_continuous
  rw [identity, integral_add (continuous_integrable (by fun_prop))
    (continuous_integrable hp.abs), restoring_abs_phase_mean_zero, phaseCosine_abs_mean, zero_add]

theorem upward_absolute_moment_le :
    (∫ x, |TractionCapStationary.restoring x + 1| * |phaseCosine x| ∂area) ≤ upwardMomentUpper := by
  rw [upward_absolute_moment]
  unfold upwardMomentUpper
  apply (div_le_iff₀ Real.pi_pos).mpr
  linarith [Real.pi_gt_d6]

end

end Navier.Semantics.TractionCapStationaryFamilyMoments

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phase

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.mixedMomentUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.mixedMomentUpper

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.upwardMomentUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.upwardMomentUpper

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stress_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stress_coordinate

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_add_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.stressProfile_add_pi

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_abs_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.phaseCosine_abs_mean

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.mixed_absolute_moment_le

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_mean_zero

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.restoring_abs_phase_mean_zero

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment

/-- info: 'Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilyMoments.upward_absolute_moment_le
