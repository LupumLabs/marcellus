import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar consequences of the dual shear estimates at amplitude 24

The trajectory estimates themselves require the sine commutator and a
passage to the infinite chain. The whole operator and the specific
observation pay different constants.
-/

namespace Navier.Shear.Chain

open Real

set_option autoImplicit false
noncomputable section

def operatorEnvelope (t : ℝ) :=
  exp (-(2*t)) * (1 + 24 * √(5/3) * t + 288 / √2 * t^2)

/-- Separate maxima of the constant, linear and quadratic terms suffice. -/
theorem operator_cap {t : ℝ} (ht : 0 ≤ t) : operatorEnvelope t < 35 := by
  have lin : 24 * √(5/3) ≤ 31 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5/3)]
  have quad : 288 / √2 ≤ 204 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  have one : 1 ≤ exp (2*t) := one_le_exp (by positivity)
  have first : 2*t * 2.71828 ≤ exp (2*t) := by
    calc
      _ ≤ exp (2*t-1) * exp 1 := by
        gcongr
        · linarith [add_one_le_exp (2*t-1)]
        · linarith [exp_one_gt_d9]
      _ = _ := by rw [← exp_add, sub_add_cancel]
  have second : (t * 2.71828)^2 ≤ exp (2*t) := by
    rw [two_mul, exp_add, ← sq]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ exp (t-1) * exp 1 := by
        gcongr
        · linarith [add_one_le_exp (t-1)]
        · linarith [exp_one_gt_d9]
      _ = _ := by rw [← exp_add, sub_add_cancel]
  rw [operatorEnvelope, exp_neg, inv_mul_lt_iff₀ (exp_pos _)]
  linarith only [one, first, second, mul_le_mul_of_nonneg_right lin ht,
    mul_le_mul_of_nonneg_right quad (sq_nonneg t)]

/-- The three squared dual components, with a common factor 1/8. -/
def sensorPolynomial (t : ℝ) :=
  (6 + (1 + 24 * √3 * t)^2 + (1 + 48*t + 288 * √3 * t^2)^2) / 8

def sensorEnvelope (t : ℝ) := exp (-(4*t)) * sensorPolynomial t

private theorem at_four : sensorPolynomial 4 < exp 16 * 0.941 := by
  have upper : √3 ≤ 1.732051 := sqrt_le_iff.mpr (by norm_num)
  have lower : (2.71828 : ℝ)^16 ≤ exp 16 := by
    simpa using (show (2.71828 : ℝ)^16 ≤ exp (↑(16 : ℕ) * 1) by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have eq : sensorPolynomial 4 = 7970737 + 222360 * √3 := by
    unfold sensorPolynomial
    linear_combination 2655360 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linarith only [upper, lower, eq]

/-- Dominate each component by its value at four times exp(2(t-4)). -/
theorem sensor_late {t : ℝ} (ht : 4 ≤ t) : sensorEnvelope t < 0.941 := by
  let r := exp (t-4)
  have hr : 1 ≤ r := one_le_exp (sub_nonneg.mpr ht)
  have hr2 : 1 ≤ r^2 := one_le_pow₀ hr
  have lower : t ≤ 4*r := by unfold r; linarith [add_one_le_exp (t-4)]
  have hl : t ≤ 4*r^2 := lower.trans (by nlinarith)
  have hp : 0 ≤ t := by linarith
  have hq : t^2 ≤ 4^2*r^2 := by rw [← mul_pow]; gcongr
  have poly : sensorPolynomial t ≤ sensorPolynomial 4 * (r^2)^2 := by
    unfold sensorPolynomial
    rw [div_mul_eq_mul_div, add_mul, add_mul, ← mul_pow, ← mul_pow, add_mul, add_mul,
      one_mul, add_mul, one_mul, mul_assoc (24 * √3), mul_assoc 48, mul_assoc (288 * √3)]
    gcongr
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr2)
  rw [sensorEnvelope, exp_neg, inv_mul_lt_iff₀ (exp_pos _)]
  refine poly.trans_lt ((mul_lt_mul_of_pos_right at_four (by positivity : 0 < (r^2)^2)).trans_eq ?_)
  unfold r
  rw [← pow_mul, ← exp_nat_mul, mul_right_comm, ← exp_add]
  ring_nf

end
end Navier.Shear.Chain

/-- info: 'Navier.Shear.Chain.operator_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.operator_cap

/-- info: 'Navier.Shear.Chain.sensor_late' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.sensor_late
