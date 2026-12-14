import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# An integrable shear smoothing bound

The heat factor pays for one spatial derivative at positive times.
The value assigned to the singular power at zero does not enter the integral.
-/

namespace Navier.Shear.Nonlinear

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

def smoothing (s : ℝ) : ℝ := 27 * (1 + s ^ (-(1 / 2) : ℝ) / 2)

theorem smoothing_integrable {a b : ℝ} : IntervalIntegrable smoothing volume a b := by
  have hi : IntervalIntegrable (fun s => s ^ (-(1 / 2) : ℝ)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact ((intervalIntegrable_const (c := (1 : ℝ))).add (hi.div_const 2)).const_mul 27

theorem smoothing_integral_eq (T : ℝ) :
    (∫ s in (0 : ℝ)..T, smoothing s) = 27 * (T + √T) := by
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  unfold smoothing
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegral.intervalIntegrable_rpow' hr).div_const 2), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div, integral_rpow (Or.inl hr),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), ← sqrt_eq_rpow]
  ring

theorem smoothing_integral {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 0.7) :
    (∫ s in (0 : ℝ)..T, smoothing s) ≤ 50 := by
  rw [smoothing_integral_eq]
  have h : √T ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hT.2]⟩
  linarith only [hT.2, h]

/-- The tangent to the exponential at one bounds the square of the
weighted heat multiplier, uniformly in the nonnegative frequency. -/
theorem smoothing_pointwise {s k : ℝ} (hs : s ∈ Ioc (0 : ℝ) 0.7) (_hk : 0 ≤ k) :
    exp (-s * k ^ 2) * (1 + k) * (1 + 36 * s) ≤ smoothing s := by
  have hpos := hs.1
  have hx : 0 ≤ s * k ^ 2 := by positivity
  have tangent : 2 * (s * k ^ 2) * 2 ≤ exp (s * k ^ 2 + s * k ^ 2) := by
    calc
      _ ≤ exp (2 * (s * k ^ 2) - 1) * exp 1 := by
        apply mul_le_mul _ _ (by norm_num) (exp_pos _).le
        · linarith only [add_one_le_exp (2 * (s * k ^ 2) - 1)]
        · linarith only [add_one_le_exp 1]
      _ = _ := by rw [← exp_add, sub_add_cancel, two_mul]
  have grad : 2 * √s * k ≤ exp (s * k ^ 2) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [mul_pow, mul_pow, sq_sqrt hpos.le, sq (exp _), ← exp_add]
    linarith only [tangent]
  have weight : exp (-s * k ^ 2) * k ≤ s ^ (-(1 / 2) : ℝ) / 2 := by
    rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), Real.rpow_neg hpos.le,
      ← sqrt_eq_rpow, ← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      ← div_eq_mul_inv, le_div_iff₀ (sqrt_pos.mpr hpos)]
    linarith only [grad]
  have zeroth : exp (-s * k ^ 2) ≤ 1 := by rw [neg_mul]; exact exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  rw [smoothing, mul_comm 27]
  apply mul_le_mul _ (by linarith only [hs.2]) (by positivity) (by positivity)
  rw [mul_add, mul_one]
  exact add_le_add zeroth weight

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.smoothing_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.smoothing_integrable

/-- info: 'Navier.Shear.Nonlinear.smoothing_integral_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.smoothing_integral_eq

/-- info: 'Navier.Shear.Nonlinear.smoothing_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.smoothing_integral

/-- info: 'Navier.Shear.Nonlinear.smoothing_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.smoothing_pointwise
