import Navier.Analysis.ShearAdjoint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Global calibration on an energy ball

The initial adjoint must be radial in the full real energy space.
The distance penalty absorbs the quadratic stress. Unused budget
has a separate cost even at a terminal time of zero.
-/

namespace Navier.Shear.Nonlinear

open Real Set
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {h k b : H} {ε μ Q loss : ℝ}

/-- The normalization penalty makes the tangent optimum unique.
For a tangent Riesz vector b the maximizing input b / μ is itself tangent. -/
theorem tangent_loss (hμ : 0 < μ) (b k : H) :
    ‖b‖ ^ 2 / (2 * μ) - (⟪b, k⟫_ℝ - μ / 2 * ‖k‖ ^ 2) =
      μ / 2 * ‖k - μ⁻¹ • b‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm k b,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- Physical error at time zero is ε • (k - h), even for interior inputs. -/
theorem radial_deficit (unit : ‖h‖ = 1) (k : H) (ε μ : ℝ) :
    ⟪μ • h, ε • k - ε • h⟫_ℝ =
      -(ε * μ / 2) * (‖k - h‖ ^ 2 + (1 - ‖k‖ ^ 2)) := by
  rw [norm_sub_sq_real, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm k h, unit]
  ring

theorem calibration (unit : ‖h‖ = 1)
    (stress : -loss ≤ ⟪μ • h, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖ ^ 2) :
    ε * (μ / 2 - ε * Q) * ‖k - h‖ ^ 2 +
      ε * μ / 2 * (1 - ‖k‖ ^ 2) ≤ loss := by
  rw [radial_deficit unit, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at stress
  linarith only [stress]

theorem strict_input (hε : 0 < ε) (hμ : 0 < μ) (margin : ε * Q < μ / 2)
    (ball : ‖k‖ ≤ 1) (unit : ‖h‖ = 1)
    (stress : -loss ≤ ⟪μ • h, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖ ^ 2)
    (tie : loss ≤ 0) : k = h := by
  by_contra ne
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have s := sub_pos.mpr margin
  have slack := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg k) ball (n := 2))
  exact (not_le_of_gt (by positivity)) ((calibration unit stress).trans tie)

/-- At equality in the threshold a different unit input can tie,
even with an exact radial adjoint and the stress bound saturated. -/
theorem threshold_tie :
    ∃ h k : ℝ, ‖h‖ = 1 ∧ ‖k‖ = 1 ∧ k ≠ h ∧
      ⟪(2 : ℝ) • h, k - h⟫_ℝ + ‖k - h‖ ^ 2 = 0 := by
  exact ⟨1, -1, by norm_num [Real.norm_eq_abs, Real.inner_apply]⟩

/-- The reported relative energy exponent is at most 10 + 1100 ε.
Rounding it up to 11 still pays for the same input gap. -/
private theorem stress_cap {t : ℝ} (ht : t ≤ 1) :
    (∫ s in (0 : ℝ)..t, 250 * exp (11 * s)) ≤ 3000000 := by
  have exp11 : exp 11 ≤ (11 / 4 : ℝ)^11 := by
    simpa using (show exp (↑(11 : ℕ) * 1) ≤ (11 / 4 : ℝ)^11 by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _)
  have bound := (exp_le_exp.mpr (show 11 * t ≤ 11 by linarith)).trans exp11
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp
    (by norm_num : (11 : ℝ) ≠ 0), integral_exp, mul_zero, exp_zero, smul_eq_mul]
  linarith

/-- The same stress allowance controls both signs of the comparison. -/
theorem AdjointComparison.uniform_abs {v W ψ : ℝ → H} {t : ℝ}
    (c : AdjointComparison v W ψ t (fun _ => 250) (fun s => exp (11 * s)))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |⟪ψ t, v t - W t⟫_ℝ - ⟪ψ 0, v 0 - W 0⟫_ℝ| ≤ 3000000 * ‖v 0 - W 0‖ ^ 2 :=
  c.endpoint_abs ht.1 (Continuous.intervalIntegrable (by fun_prop) _ _) (stress_cap ht.2)

/-- Real-output loss for each competitor separately. No regularity
or uniqueness of the solution map on the energy ball is assumed. -/
theorem AdjointComparison.input_gap {v W ψ : ℝ → H} {t : ℝ}
    (c : AdjointComparison v W ψ t (fun _ => 250) (fun s => exp (11 * s)))
    (ht : t ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) (1 / 10^9))
    (init : v 0 = ε • k) (ball : ‖k‖ ≤ 1) (ref : W 0 = ε • h) (unit : ‖h‖ = 1)
    (radial : ψ 0 = μ • h) (hμ : 1 / 16 ≤ μ) :
    ε / 64 * ‖k - h‖ ^ 2 + ε / 32 * (1 - ‖k‖ ^ 2) ≤ ⟪ψ t, W t - v t⟫_ℝ := by
  have e := sub_le_iff_le_add'.mp (abs_le.mp (c.uniform_abs ht)).2
  rw [init, ref, radial, ← neg_sub (W t), inner_neg_right] at e
  have d : 1 / 64 ≤ μ / 2 - ε * 3000000 := by linarith [hε.2]
  have u := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg k) ball (n := 2))
  linarith only [calibration unit e, mul_le_mul_of_nonneg_right d
    (mul_nonneg hε.1.le (sq_nonneg (‖k - h‖))), mul_le_mul_of_nonneg_right hμ
    (mul_nonneg hε.1.le u)]

end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.tangent_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.tangent_loss

/-- info: 'Navier.Shear.Nonlinear.strict_input' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.strict_input

/-- info: 'Navier.Shear.Nonlinear.threshold_tie' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.threshold_tie

/-- info: 'Navier.Shear.Nonlinear.AdjointComparison.input_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.AdjointComparison.input_gap

/-- info: 'Navier.Shear.Nonlinear.AdjointComparison.uniform_abs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.AdjointComparison.uniform_abs
