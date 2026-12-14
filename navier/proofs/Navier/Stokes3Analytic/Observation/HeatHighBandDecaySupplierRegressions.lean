import Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplier
import Navier.Stokes3Analytic.Observation.HeatHighBandRegressions

/-! Concrete endpoint, exact lag-bin, and actual nonzero reference-source controls. -/

namespace Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions

open Set MeasureTheory Bilinear Mild Local
open HeatIntegral HeatSignedCollar HeatHighBand HeatHighBandDecaySupplier
open Reference.FinitePath HeatSignedCollarRegressions HeatSignedCollarPhysicalRegressions
open HeatMixedColumnRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

theorem exp_one_upper : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  have lower : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) lower
    _ = 1 / 2 := by norm_num

def endpoint : Endpoint 1 1 1 (1 / 2) where
  viscosity := by norm_num
  cutoff := by norm_num
  threshold := by norm_num
  upper_nonneg := by norm_num
  peak := by norm_num
  decay := by simpa only [one_mul, one_pow] using exp_one_upper

abbrev priceKernel : ℝ → ℝ := HeatHighBandDecaySupplier.kernel 1 1 1 (1 / 2)

theorem complete_kernel : TailKernel 1 1 priceKernel := endpoint.tailKernel

theorem branch_values :
    priceKernel (1 / 2) = smoothingKernel 1 (1 / 2) ∧
      priceKernel 1 = 1 / 2 ∧ priceKernel 2 = 1 / 2 := by
  refine ⟨kernel_of_lt (by norm_num), ?_, ?_⟩
  · norm_num [priceKernel, HeatHighBandDecaySupplier.kernel]
  · norm_num [priceKernel, HeatHighBandDecaySupplier.kernel]

/-- The supplier can jump upward at the threshold; the primitive remains exact. -/
theorem threshold_value_differs : smoothingKernel 1 1 < priceKernel 1 := by
  have exponential : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have four : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  calc
    smoothingKernel 1 1 = (2 * Real.exp 1) ^ (-(1 / 2 : ℝ)) := by
      simp only [smoothingKernel, mul_one, neg_div]
    _ < (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by linarith) (by norm_num)
    _ = 1 / 2 := by rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, four]; norm_num
    _ = priceKernel 1 := branch_values.2.1.symm

theorem exact_integrals :
    (∫ lag in (0 : ℝ)..(1 / 2), priceKernel lag) = Real.sqrt (1 / Real.exp 1) ∧
      (∫ lag in (0 : ℝ)..1, priceKernel lag) = Real.sqrt (2 / Real.exp 1) ∧
      (∫ lag in (0 : ℝ)..3, priceKernel lag) = Real.sqrt (2 / Real.exp 1) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
      kernel_integral_of_le (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
  · simpa only [mul_one] using
      kernel_integral_of_le (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 1)
        (by norm_num) (by norm_num) le_rfl
  · simpa only [mul_one, one_mul, show (3 : ℝ) - 1 = 2 by norm_num,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num] using
      kernel_integral_of_ge (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 3)
        (by norm_num) (by norm_num) (by norm_num)

theorem threshold_primitive_agrees :
    (∫ lag in (0 : ℝ)..1, priceKernel lag) = Real.sqrt (2 / Real.exp 1) + (1 / 2) * (1 - 1) := by
  simpa only [mul_one, one_mul] using
    kernel_integral_of_ge (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 1)
      (by norm_num) (by norm_num) le_rfl

theorem zero_target : IntervalIntegrable priceKernel volume 0 0 ∧
    (∫ lag in (0 : ℝ)..0, priceKernel lag) = 0 := by
  refine ⟨kernel_intervalIntegrable (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp

theorem finite_far_bin : (∫ lag in (1 : ℝ)..3, priceKernel lag) = 1 := by
  have split := intervalIntegral.integral_add_adjacent_intervals
    (kernel_intervalIntegrable (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 1)
      (by norm_num) (by norm_num) (by norm_num))
    ((kernel_intervalIntegrable (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 1)
      (by norm_num) (by norm_num) (by norm_num)).symm.trans
        (kernel_intervalIntegrable (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 3)
          (by norm_num) (by norm_num) (by norm_num)))
  rw [exact_integrals.2.1, exact_integrals.2.2] at split
  linarith

theorem exp_half_upper : Real.exp (-(1 / 2 : ℝ)) ≤ (2 / 3 : ℝ) := by
  have lower : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  calc
    Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
    _ ≤ (3 / 2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2) lower
    _ = 2 / 3 := by norm_num

def lowerEndpoint : Endpoint 1 1 1 (2 / 3) :=
  Endpoint.of_lower_parameter (alpha := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [one_pow, mul_one] using exp_half_upper)

theorem strict_lower_parameter : (1 / 2 : ℝ) < 1 * 1 ∧
    Real.exp (-(1 * 1 * (1 : ℝ) ^ 2)) ≤ 2 / 3 ∧
      TailKernel 1 1 (HeatHighBandDecaySupplier.kernel 1 1 1 (2 / 3)) ∧ (2 / 3 : ℝ) < 1 := by
  exact ⟨by norm_num, lowerEndpoint.decay, lowerEndpoint.tailKernel, by norm_num⟩

/-- The actual path is the original zero mild solution. Its real 3D reference interacts. -/
def source : ℝ → Coeff := HeatReference.nonlinear periods (fun _ => 0)
  (HeatMixedColumnRegressions.interactingPiece 1).value

theorem source_eq : source = fun _ => B periods velocity3 velocity3 := by
  funext t
  simpa only [source, one_mul, Complex.ofReal_one, one_smul] using interacting_source 1 t

theorem source_integral_nonzero : heatIntegral 1 periods 2 0 2 source output ≠ 0 := by
  have integral : heatIntegral 1 periods 2 0 2 source output =
      (∫ t in (0 : ℝ)..2, heat 1 (2 - t) periods output) • B periods velocity3 velocity3 output := by
    simp only [heatIntegral, source_eq, S, Reference.Residual.ofReal_smul]
    exact intervalIntegral.integral_smul_const _ _
  have positive : 0 < ∫ t in (0 : ℝ)..2, heat 1 (2 - t) periods output := by
    apply intervalIntegral.integral_pos (by norm_num)
      (show ContinuousOn (fun t => heat 1 (2 - t) periods output) (Icc 0 2) by
        unfold heat; fun_prop)
    · intro t _
      exact (heat_pos _ _ _ _).le
    · exact ⟨1, by norm_num, heat_pos _ _ _ _⟩
  have coefficient : B periods velocity3 velocity3 output ≠ 0 := by
    intro zero
    have coord := congrArg (fun z : HeatMixedColumn.Vector => z 2) zero
    rw [HeatHighBandRegressions.nonlinear_output.2] at coord
    norm_num at coord
  rw [integral]
  exact smul_ne_zero positive.ne' coefficient

def sourceBudget : ℝ := interactingMass 1 * interactingMass 1 + interactingMass 1 ^ 2 / 2

/-- Only the nonlinear source is charged here; known history debts remain separate. -/
theorem actual_source_integral_control :
    (∀ t, (0 : Coeff) = mild 1 periods 0 (Reference.Residual.forcing 1 periods 0) (fun _ => 0) t) ∧
      IsReal velocity3 ∧ heatIntegral 1 periods 2 0 2 source output ≠ 0 ∧
      Summable (fun l => highWeight periods 1 l * ‖heatIntegral 1 periods 2 0 2 source l‖) ∧
      mass periods 1 (heatIntegral 1 periods 2 0 2 source) ≤
        (Real.sqrt (2 / Real.exp 1) + 1 / 2) * sourceBudget := by
  have integrable : IntervalIntegrable (fun t => priceKernel (2 - t) * sourceBudget) volume 0 2 := by
    have reflected : IntervalIntegrable (fun t => priceKernel (2 - t)) volume 0 2 := by
      simpa only [sub_zero, sub_self] using ((kernel_intervalIntegrable (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 2)
        (by norm_num) (by norm_num) (by norm_num)).comp_sub_left 2).symm
    exact reflected.mul_const sourceBudget
  have controlled := nonlinear_integral_mass_le (nu := 1) (F := 1) (T := 2) (b := 0) (c := 2)
    (u := fun _ => 0)
    (V := fun _ => interactingMass 1) (r := fun _ => interactingMass 1) (k := priceKernel)
    (HeatMixedColumnRegressions.interactingPiece 1)
    (by norm_num) (by norm_num) (by norm_num) ((zeroPiece periods).pathIn 2)
    (fun _ _ _ => by simp) endpoint.tailKernel
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => by
      simp only [HeatMixedColumnRegressions.interactingPiece, zero_sub, normRho,
        Pi.neg_apply, norm_neg, interactingMass]
      exact le_rfl) integrable
  refine ⟨zero_mild periods 1, velocity3_real, source_integral_nonzero, controlled.1, ?_⟩
  have exactPrice : (∫ t in (0 : ℝ)..2, priceKernel (2 - t) * sourceBudget) =
      (Real.sqrt (2 / Real.exp 1) + 1 / 2) * sourceBudget := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left]
    norm_num only [sub_self, sub_zero]
    rw [kernel_integral_of_ge (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact controlled.2.trans_eq exactPrice

end
end Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.complete_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.complete_kernel

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.threshold_value_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.threshold_value_differs

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.exact_integrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.exact_integrals

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.threshold_primitive_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.threshold_primitive_agrees

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.zero_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.zero_target

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.finite_far_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.finite_far_bin

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.strict_lower_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.strict_lower_parameter

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.source_integral_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.source_integral_nonzero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.actual_source_integral_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions.actual_source_integral_control
