import Navier.Semantics.DriftNearUniformWeakShape
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Depth shape bounds the moment by the survival of the same weak profile. -/

namespace Navier.Semantics.DriftNearUniformWeakMoment

open Filter Set MeasureTheory
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformStepComparison (cumulative)
open DriftNearUniformWeakEnergy (WeakSlabSolution)
open DriftNearUniformWeakShape (trace_primitive_eq_profile)
open DriftShearBound (profileMoment)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- A nondecreasing, concave cumulative integral forces nonnegative velocity
almost everywhere and bounds the moment by half the squared actual mass. -/
theorem profile_bounds_of_cumulative_shape {h : ℝ} (depth : 0 ≤ h) {U : ℝ → ℝ}
    (admitted : MemLp U 2 (depthMeasure h))
    (monotone : MonotoneOn (fun y => ∫ z in (0 : ℝ)..y, U z) (Icc 0 h))
    (concave : ConcaveOn ℝ (Icc 0 h) (fun y => ∫ z in (0 : ℝ)..y, U z)) :
    (∀ᵐ y ∂depthMeasure h, 0 ≤ U y) ∧
      profileMoment h U ≤ (∫ y in (0 : ℝ)..h, U y) ^ 2 / 2 := by
  let W (y : ℝ) := ∫ z in (0 : ℝ)..y, U z
  let halfSquare (y : ℝ) := (1 / 2 : ℝ) * W y ^ 2
  have zeroAtSurface : W 0 = 0 := intervalIntegral.integral_same
  have intU : IntervalIntegrable U volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le depth).mpr (admitted.integrable (by norm_num))
  have acW : AbsolutelyContinuousOnInterval W 0 h :=
    intU.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have acHalf : AbsolutelyContinuousOnInterval halfSquare 0 h := by
    simpa only [halfSquare, pow_two] using
      AbsolutelyContinuousOnInterval.const_mul (1 / 2) (acW.fun_mul acW)
  have interior : ∀ᵐ y ∂depthMeasure h, y ∈ Ioo 0 h := by
    change ∀ᵐ y ∂volume.restrict (Icc 0 h), y ∈ Ioo 0 h
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have derivative : ∀ᵐ y ∂depthMeasure h, HasDerivAt W (U y) y := by
    filter_upwards [ae_restrict_of_ae intU.ae_hasDerivAt_integral, interior] with y actual hy
    exact actual (by simpa only [uIcc_of_le depth] using Ioo_subset_Icc_self hy) 0 left_mem_uIcc
  have nonnegative : ∀ᵐ y ∂depthMeasure h, 0 ≤ U y := by
    filter_upwards [interior, derivative] with y hy dy
    rw [← dy.deriv, ← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    exact monotone.derivWithin_nonneg
  have depthBound : ∀ᵐ y ∂depthMeasure h, ‖(id : ℝ → ℝ) y‖ ≤ h := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (Real.norm_of_nonneg hy.1).le.trans hy.2
  have intMoment : IntervalIntegrable (fun y => y * U y ^ 2) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le depth).mpr
      (admitted.integrable_sq.bdd_mul continuous_id.aestronglyMeasurable depthBound)
  have dominated : (fun y => y * U y ^ 2) ≤ᵐ[depthMeasure h] deriv halfSquare := by
    filter_upwards [interior, derivative, nonnegative] with y hy dy positive
    have secant := concave.le_slope_of_hasDerivAt
      (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, depth⟩) (Ioo_subset_Icc_self hy) hy.1 dy
    have bound : U y ≤ W y / y := by
      simpa only [slope, sub_zero, vsub_eq_sub, intervalIntegral.integral_same, smul_eq_mul, inv_mul_eq_div]
        using secant
    have below : y * U y ≤ W y := by
      rw [mul_comm]
      exact (le_div_iff₀ hy.1).mp bound
    have dHalf : HasDerivAt halfSquare (W y * U y) y :=
      ((dy.pow 2).const_mul (1 / 2)).congr_deriv (by ring)
    rw [dHalf.deriv, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right below positive
  refine ⟨nonnegative, ?_⟩
  calc
    profileMoment h U ≤ ∫ y in (0 : ℝ)..h, deriv halfSquare y :=
      intervalIntegral.integral_mono_ae_restrict depth intMoment acHalf.intervalIntegrable_deriv dominated
    _ = (∫ y in (0 : ℝ)..h, U y) ^ 2 / 2 := by
      rw [acHalf.integral_deriv_eq_sub]
      change (1 / 2 : ℝ) * W h ^ 2 - (1 / 2 : ℝ) * W 0 ^ 2 = W h ^ 2 / 2
      rw [zeroAtSurface]
      ring

/-- The weak trace gives the sharper bound for its own original physical
velocity at the same closed-window time. -/
theorem weak_profile_bounds_of_cumulative_shape {h T : ℝ} {depth : 0 ≤ h}
    {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : WeakSlabSolution h T depth U Uy K q) {t : ℝ} (time : t ∈ Icc 0 T)
    (monotone : MonotoneOn (cumulative (solution.stateTrace t)) (Icc 0 h))
    (concave : ConcaveOn ℝ (Icc 0 h) (cumulative (solution.stateTrace t))) :
    (∀ᵐ y ∂depthMeasure h, 0 ≤ U t y) ∧
      profileMoment h (U t) ≤ (∫ y in (0 : ℝ)..h, U t y) ^ 2 / 2 := by
  have admitted : MemLp (U t) 2 (depthMeasure h) :=
    (Lp.memLp (solution.stateTrace t)).ae_eq (solution.originalProfile t time)
  have same : EqOn (cumulative (solution.stateTrace t))
      (fun y => ∫ z in (0 : ℝ)..y, U t z) (Icc 0 h) :=
    fun _ hy => trace_primitive_eq_profile solution time hy
  refine profile_bounds_of_cumulative_shape depth admitted ?_ (concave.congr same)
  intro x hx y hy hxy
  rw [← same hx, ← same hy]
  exact monotone hx hy hxy

end
end Navier.Semantics.DriftNearUniformWeakMoment

/-- info: 'Navier.Semantics.DriftNearUniformWeakMoment.profile_bounds_of_cumulative_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakMoment.profile_bounds_of_cumulative_shape

/-- info: 'Navier.Semantics.DriftNearUniformWeakMoment.weak_profile_bounds_of_cumulative_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakMoment.weak_profile_bounds_of_cumulative_shape
