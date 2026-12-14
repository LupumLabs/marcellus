import Navier.Stokes3Analytic.Observation.HeatHighBand
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! An endpoint exponential bound supplies a complete positive-lag high-output kernel. -/

namespace Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier

open Set MeasureTheory
open HeatHighBand

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

structure Endpoint (nu F tau D : ℝ) : Prop where
  viscosity : 0 < nu
  cutoff : 0 ≤ F
  threshold : 0 < tau
  upper_nonneg : 0 ≤ D
  peak : 1 ≤ 2 * nu * tau * F ^ 2
  decay : Real.exp (-(nu * tau * F ^ 2)) ≤ D

/-- The equality case uses the supplied endpoint bound. -/
def kernel (nu F tau D lag : ℝ) : ℝ :=
  if lag < tau then smoothingKernel nu lag else F * D

theorem kernel_of_lt {nu F tau D lag : ℝ} (near : lag < tau) :
    kernel nu F tau D lag = smoothingKernel nu lag := if_pos near

theorem kernel_of_le {nu F tau D lag : ℝ} (far : tau ≤ lag) :
    kernel nu F tau D lag = F * D := if_neg (not_lt.mpr far)

theorem kernel_at_threshold (nu F tau D : ℝ) : kernel nu F tau D tau = F * D :=
  kernel_of_le le_rfl

theorem Endpoint.cutoff_pos {nu F tau D : ℝ} (e : Endpoint nu F tau D) : 0 < F := by
  by_contra positive
  have zero : F = 0 := le_antisymm (le_of_not_gt positive) e.cutoff
  have peak := e.peak
  rw [zero] at peak
  norm_num at peak

theorem Endpoint.upper_pos {nu F tau D : ℝ} (e : Endpoint nu F tau D) : 0 < D :=
  (Real.exp_pos _).trans_le e.decay

/-- A lower heat parameter gives a conservative endpoint without asserting time equality. -/
def Endpoint.of_lower_parameter {nu F tau D alpha : ℝ}
    (viscosity : 0 < nu) (cutoff : 0 ≤ F) (threshold : 0 < tau) (upper_nonneg : 0 ≤ D)
    (peak : 1 ≤ 2 * nu * tau * F ^ 2) (lower : alpha ≤ nu * tau)
    (decay : Real.exp (-(alpha * F ^ 2)) ≤ D) : Endpoint nu F tau D where
  viscosity := viscosity
  cutoff := cutoff
  threshold := threshold
  upper_nonneg := upper_nonneg
  peak := peak
  decay := (Real.exp_le_exp.mpr (by
    have order := mul_le_mul_of_nonneg_right lower (sq_nonneg F)
    linarith)).trans decay

theorem Endpoint.tailKernel {nu F tau D : ℝ} (e : Endpoint nu F tau D) :
    TailKernel nu F (kernel nu F tau D) where
  nonneg := by
    intro lag time
    by_cases near : lag < tau
    · rw [kernel_of_lt near]
      exact (smoothingKernel_valid (F := F) e.viscosity).nonneg lag time
    · rw [kernel_of_le (le_of_not_gt near)]
      exact mul_nonneg e.cutoff e.upper_nonneg
  bound := by
    intro lag time q high
    by_cases near : lag < tau
    · rw [kernel_of_lt near]
      exact (smoothingKernel_valid e.viscosity).bound lag time q high
    · rw [kernel_of_le (le_of_not_gt near)]
      have order := mul_le_mul_of_nonneg_left (le_of_not_gt near)
        (mul_nonneg e.viscosity.le (sq_nonneg q))
      calc
        q * Real.exp (-(nu * q ^ 2 * lag)) ≤ q * Real.exp (-(nu * q ^ 2 * tau)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (e.cutoff.trans high.le)
        _ ≤ F * Real.exp (-(nu * F ^ 2 * tau)) :=
          tail_endpoint_le e.cutoff e.viscosity.le e.threshold.le e.peak high.le
        _ = F * Real.exp (-(nu * tau * F ^ 2)) := by congr 2; ring
        _ ≤ F * D := mul_le_mul_of_nonneg_left e.decay e.cutoff

private theorem smoothing_factor {nu lag : ℝ} (viscosity : 0 < nu) (time : 0 ≤ lag) :
    smoothingKernel nu lag = (2 * Real.exp 1 * nu) ^ (-(1 / 2 : ℝ)) * lag ^ (-(1 / 2 : ℝ)) := by
  simp only [smoothingKernel, neg_div]
  exact Real.mul_rpow (by positivity) time

theorem smoothing_intervalIntegrable {nu t : ℝ} (viscosity : 0 < nu) (time : 0 ≤ t) :
    IntervalIntegrable (smoothingKernel nu) volume 0 t := by
  have power : IntervalIntegrable (fun lag : ℝ => lag ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply (power.const_mul ((2 * Real.exp 1 * nu) ^ (-(1 / 2 : ℝ)))).congr
  intro lag inside
  have nonneg : 0 ≤ lag := (show lag ∈ Ioc 0 t by
    simpa only [uIoc_of_le time] using inside).1.le
  exact (smoothing_factor viscosity nonneg).symm

theorem smoothing_integral {nu t : ℝ} (viscosity : 0 < nu) (time : 0 ≤ t) :
    (∫ lag in (0 : ℝ)..t, smoothingKernel nu lag) = Real.sqrt (2 * t / (Real.exp 1 * nu)) := by
  have equal : (∫ lag in (0 : ℝ)..t, smoothingKernel nu lag) =
      ∫ lag in (0 : ℝ)..t, (2 * Real.exp 1 * nu) ^ (-(1 / 2 : ℝ)) * lag ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le time
    intro lag inside
    exact smoothing_factor viscosity inside.1.le
  rw [equal, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  norm_num only [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * nu),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc
    _ = Real.sqrt (4 * t / (2 * Real.exp 1 * nu)) := by
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 4 * t),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 from
          (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
      ring
    _ = Real.sqrt (2 * t / (Real.exp 1 * nu)) := by
      congr 1
      field_simp
      ring

private theorem near_integrable {nu F tau D t : ℝ}
    (viscosity : 0 < nu) (time : 0 ≤ t) (near : t ≤ tau) :
    IntervalIntegrable (kernel nu F tau D) volume 0 t := by
  apply (smoothing_intervalIntegrable viscosity time).congr_uIoo
  rw [uIoo_of_le time]
  intro lag inside
  exact (kernel_of_lt (inside.2.trans_le near)).symm

private theorem far_integrable {nu F tau D t : ℝ} (far : tau ≤ t) :
    IntervalIntegrable (kernel nu F tau D) volume tau t := by
  apply (intervalIntegrable_const (c := F * D)).congr_uIoo
  rw [uIoo_of_le far]
  intro lag inside
  exact (kernel_of_le inside.1.le).symm

theorem kernel_intervalIntegrable {nu F tau D t : ℝ}
    (viscosity : 0 < nu) (threshold : 0 < tau) (time : 0 ≤ t) :
    IntervalIntegrable (kernel nu F tau D) volume 0 t := by
  by_cases near : t ≤ tau
  · exact near_integrable viscosity time near
  · exact (near_integrable viscosity threshold.le le_rfl).trans (far_integrable (le_of_not_ge near))

/-- Open-interval equality retains the near primitive when t equals the threshold. -/
theorem kernel_integral_of_le {nu F tau D t : ℝ}
    (viscosity : 0 < nu) (time : 0 ≤ t) (near : t ≤ tau) :
    (∫ lag in (0 : ℝ)..t, kernel nu F tau D lag) = Real.sqrt (2 * t / (Real.exp 1 * nu)) := by
  calc
    _ = ∫ lag in (0 : ℝ)..t, smoothingKernel nu lag := by
      apply intervalIntegral.integral_congr_Ioo_of_le time
      intro lag inside
      exact kernel_of_lt (inside.2.trans_le near)
    _ = _ := smoothing_integral viscosity time

theorem kernel_integral_of_ge {nu F tau D t : ℝ}
    (viscosity : 0 < nu) (threshold : 0 < tau) (far : tau ≤ t) :
    (∫ lag in (0 : ℝ)..t, kernel nu F tau D lag) =
      Real.sqrt (2 * tau / (Real.exp 1 * nu)) + F * D * (t - tau) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (near_integrable viscosity threshold.le le_rfl) (far_integrable far),
    kernel_integral_of_le viscosity threshold.le le_rfl]
  have equal : (∫ lag in tau..t, kernel nu F tau D lag) = ∫ _ in tau..t, F * D := by
    apply intervalIntegral.integral_congr_Ioo_of_le far
    intro lag inside
    exact kernel_of_le inside.1.le
  rw [equal, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem kernel_integral {nu F tau D t : ℝ}
    (viscosity : 0 < nu) (threshold : 0 < tau) (time : 0 ≤ t) :
    (∫ lag in (0 : ℝ)..t, kernel nu F tau D lag) =
      if t ≤ tau then Real.sqrt (2 * t / (Real.exp 1 * nu))
      else Real.sqrt (2 * tau / (Real.exp 1 * nu)) + F * D * (t - tau) := by
  split_ifs with near
  · exact kernel_integral_of_le viscosity time near
  · exact kernel_integral_of_ge viscosity threshold (le_of_not_ge near)

end
end Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.Endpoint.of_lower_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.Endpoint.of_lower_parameter

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.Endpoint.tailKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.Endpoint.tailKernel

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.smoothing_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.smoothing_integral

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_intervalIntegrable

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_integral_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_integral_of_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_integral_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_integral_of_ge

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier.kernel_integral
