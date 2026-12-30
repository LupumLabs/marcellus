import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Gaussian integrals for the sweep

Two Gamma integrals represent the inverse distance and its cube. Completing a square
in each of the two coordinates gives the integral of the product of two Gaussians on
the wall. The first coordinate has scale δ, which contributes the factor 1/δ.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real

set_option autoImplicit false

/-- For r > 0 the integral over s > 0 of √s exp(-(s r)) is √π / (2 √r³). -/
theorem sqrt_mul_exp_integral {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), Real.sqrt s * Real.exp (-(s * r)) =
      Real.sqrt π / (2 * Real.sqrt r ^ 3) := by
  have h : 0 < (1 : ℝ) / 2 := by norm_num
  calc
    _ = ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 + 1 - 1 : ℝ) * Real.exp (-(r * s)) := by
      simp_rw [add_sub_cancel_right, Real.sqrt_eq_rpow, mul_comm r]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr,
        Real.Gamma_add_one h.ne', Real.Gamma_one_half_eq, one_div r,
        Real.rpow_add (inv_pos.mpr hr), ← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.rpow_one]
      have hs := Real.sq_sqrt hr.le
      have hs' := Real.sqrt_pos.mpr hr
      field_simp
      nlinarith [congrArg (fun t => t * Real.sqrt π) hs]

/-- For r > 0 the function √s exp(-(s r)) of s is integrable over the positive half-line. -/
theorem sqrt_mul_exp_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => Real.sqrt s * Real.exp (-(s * r))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [sqrt_mul_exp_integral hr]
  positivity

/-- For r > 0 the integral over t > 0 of exp(-(t r)) / √t is √π / √r. -/
theorem exp_div_sqrt_integral {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t * r)) / Real.sqrt t = Real.sqrt π / Real.sqrt r := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(r * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      change 0 < t at ht
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht.le,
        ← Real.sqrt_eq_rpow, mul_comm r, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr,
        Real.Gamma_one_half_eq, one_div r, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
      ring

/-- For r > 0 the function exp(-(t r)) / √t of t is integrable over the positive
half-line. -/
theorem exp_div_sqrt_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t * r)) / Real.sqrt t) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [exp_div_sqrt_integral hr]
  positivity

private theorem gaussian_line {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 ≤ t) (a b : ℝ) :
    ∫ x : ℝ, Real.exp (-(s * (δ * x - a) ^ 2 + t * (δ * x - b) ^ 2)) =
      Real.exp (-(s * t / (s + t) * (a - b) ^ 2)) * (δ⁻¹ * Real.sqrt (π / (s + t))) := by
  let m := (s * a + t * b) / (s + t)
  have hst := add_pos_of_pos_of_nonneg hs ht
  calc
    _ = ∫ x : ℝ, Real.exp (-(s * t / (s + t) * (a - b) ^ 2)) *
        Real.exp (-(s + t) * (δ * x - m) ^ 2) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      dsimp [m]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left
          (fun x : ℝ => Real.exp (-(s + t) * (x - m) ^ 2)),
        integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(s + t) * x ^ 2)),
        integral_gaussian, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul]

/-- For δ > 0, s > 0 and t ≥ 0 and points a, b of the plane, the integral over w of the
product of the Gaussians exp(-s ((δ w.1 - a.1)² + (w.2 - a.2)²)) and
exp(-t ((δ w.1 - b.1)² + (w.2 - b.2)²)) is π / (δ (s + t)) times
exp(-(s t / (s + t)) ((a.1 - b.1)² + (a.2 - b.2)²)). -/
theorem gauss_integral {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 ≤ t) (a b : ℝ × ℝ) :
    ∫ w : ℝ × ℝ, Real.exp (-(s * ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2) +
        t * ((δ * w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2))) =
      π / (δ * (s + t)) *
        Real.exp (-(s * t / (s + t) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2))) := by
  let f (δ a b x : ℝ) := Real.exp (-(s * (δ * x - a) ^ 2 + t * (δ * x - b) ^ 2))
  calc
    _ = ∫ w : ℝ × ℝ, f δ a.1 b.1 w.1 * f 1 a.2 b.2 w.2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      unfold f
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [Measure.volume_eq_prod, integral_prod_mul (f δ a.1 b.1) (f 1 a.2 b.2)]
      unfold f
      rw [gaussian_line hδ hs ht, gaussian_line one_pos hs ht,
        mul_add _ ((a.1 - b.1) ^ 2), neg_add, Real.exp_add, inv_one, one_mul]
      have hsq : Real.sqrt (π / (s + t)) ^ 2 = π / (s + t) :=
        Real.sq_sqrt (by positivity)
      conv_rhs =>
        rw [show π / (δ * (s + t)) = δ⁻¹ * (π / (s + t)) by
          rw [div_eq_mul_inv, mul_inv]
          ring, ← hsq]
      ring

/-- For δ > 0, s > 0 and t ≥ 0 and points a, b of the plane, the product of the Gaussians
exp(-s ((δ w.1 - a.1)² + (w.2 - a.2)²)) and exp(-t ((δ w.1 - b.1)² + (w.2 - b.2)²)) is an
integrable function of w. -/
theorem gauss_integrable {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 ≤ t) (a b : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ =>
      Real.exp (-(s * ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2) +
        t * ((δ * w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2)))) := by
  apply Integrable.of_integral_ne_zero
  rw [gauss_integral hδ hs ht]
  positivity

end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
