import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Scalar heat estimates for a Fourier observation. The weight
`q^p exp(-ρ q - a q²)` combines a derivative of order `p` with the analytic
radius `ρ` and the elapsed heat parameter `a = ν τ`. The rationalized peak
formula also applies at `a = 0`. The unit-interval integral bounds the heat
average of a time-uniform defect in one frequency. -/

namespace Navier.Stokes3Analytic.Observation.HeatWeight

open scoped Interval

/-- The radius at which the heat weight with `p > 0` attains its maximum. -/
noncomputable def peak (p : ℕ) (ρ a : ℝ) : ℝ :=
  2 * (p : ℝ) / (ρ + Real.sqrt (ρ ^ 2 + 8 * (p : ℝ) * a))

@[simp] theorem peak_zero (p : ℕ) {ρ : ℝ} (radius : 0 < ρ) :
    peak p ρ 0 = (p : ℝ) / ρ := by
  simp only [peak, mul_zero, add_zero, Real.sqrt_sq radius.le]
  field_simp [radius.ne']
  ring

theorem peak_pos {p : ℕ} (order : 0 < p) {ρ a : ℝ} (radius : 0 < ρ) :
    0 < peak p ρ a := by
  unfold peak
  have hp : 0 < (p : ℝ) := by exact_mod_cast order
  positivity

/-- The peak satisfies the quadratic balance for the power and the two exponential weights. -/
theorem peak_balance (p : ℕ) {ρ a : ℝ} (radius : 0 < ρ) (heat : 0 ≤ a) :
    ρ * peak p ρ a + 2 * a * (peak p ρ a) ^ 2 = (p : ℝ) := by
  let d := Real.sqrt (ρ ^ 2 + 8 * (p : ℝ) * a)
  have hd : d ^ 2 = ρ ^ 2 + 8 * (p : ℝ) * a := Real.sq_sqrt (by positivity)
  have denom : 0 < ρ + d := add_pos_of_pos_of_nonneg radius (Real.sqrt_nonneg _)
  change ρ * (2 * (p : ℝ) / (ρ + d)) + 2 * a * (2 * (p : ℝ) / (ρ + d)) ^ 2 = (p : ℝ)
  field_simp [denom.ne']
  linear_combination -(p : ℝ) * hd

/-- The heat weight at every nonnegative frequency radius is bounded by its value at `peak`. -/
theorem le_peak {p : ℕ} (order : 0 < p) {ρ a q : ℝ} (radius : 0 < ρ) (heat : 0 ≤ a)
    (frequency : 0 ≤ q) :
    q ^ p * Real.exp (-ρ * q - a * q ^ 2) ≤
      (peak p ρ a) ^ p * Real.exp (-ρ * peak p ρ a - a * (peak p ρ a) ^ 2) := by
  let s := peak p ρ a
  have hs : 0 < s := peak_pos order radius
  have balance : ρ * s + 2 * a * s ^ 2 = (p : ℝ) := peak_balance p radius heat
  have tangent : q / s ≤ Real.exp (q / s - 1) := by
    simpa using Real.add_one_le_exp (q / s - 1)
  have power : q ^ p ≤ s ^ p * Real.exp ((p : ℝ) * (q / s - 1)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    apply pow_le_pow_left₀ frequency _ p
    simpa only [mul_comm (Real.exp (q / s - 1)) s] using (div_le_iff₀ hs).mp tangent
  -- Substituting the peak balance leaves the nonnegative square `a * (q - s)^2`.
  have exponent : (p : ℝ) * (q / s - 1) - ρ * q - a * q ^ 2 ≤ -ρ * s - a * s ^ 2 := by
    rw [← balance]
    have scale : (ρ * s + 2 * a * s ^ 2) * (q / s - 1) = (ρ + 2 * a * s) * (q - s) := by
      field_simp [hs.ne']
    rw [scale]
    nlinarith [mul_nonneg heat (sq_nonneg (q - s))]
  change q ^ p * Real.exp (-ρ * q - a * q ^ 2) ≤ s ^ p * Real.exp (-ρ * s - a * s ^ 2)
  calc
    _ ≤ (s ^ p * Real.exp ((p : ℝ) * (q / s - 1))) * Real.exp (-ρ * q - a * q ^ 2) :=
      mul_le_mul_of_nonneg_right power (Real.exp_nonneg _)
    _ = s ^ p * Real.exp ((p : ℝ) * (q / s - 1) - ρ * q - a * q ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (pow_nonneg hs.le _)

/-- Enclose the maximum using the upper radius for the power and the lower radius for decay. -/
theorem le_of_peak_enclosure {p : ℕ} (order : 0 < p) {ρ a q lo hi D : ℝ}
    (radius : 0 < ρ) (heat : 0 ≤ a) (frequency : 0 ≤ q) (lower_nonneg : 0 ≤ lo)
    (lower : lo ≤ peak p ρ a) (upper : peak p ρ a ≤ hi)
    (decay : Real.exp (-ρ * lo - a * lo ^ 2) ≤ D) :
    q ^ p * Real.exp (-ρ * q - a * q ^ 2) ≤ hi ^ p * D := by
  let s := peak p ρ a
  have hs : 0 ≤ s := lower_nonneg.trans lower
  have h_exp : Real.exp (-ρ * s - a * s ^ 2) ≤ Real.exp (-ρ * lo - a * lo ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h_linear := mul_le_mul_of_nonneg_left lower radius.le
    have h_square := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lower_nonneg lower 2) heat
    linarith
  exact (le_peak order radius heat frequency).trans <|
    mul_le_mul (pow_le_pow_left₀ hs upper p) (h_exp.trans decay) (Real.exp_nonneg _)
      (pow_nonneg (hs.trans upper) _)

/-- The line between the endpoints of the reciprocal bounds the heat decay on `[0, 1]`. -/
private theorem exp_neg_mul_le_line {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-x * t) ≤ 1 - (x / (1 + x)) * t := by
  have hxt : 0 ≤ x * t := mul_nonneg hx ht.1
  have h₁ : 0 < 1 + x * t := by positivity
  have h₂ : 0 < 1 + x := by positivity
  calc
    _ ≤ 1 / (1 + x * t) := by
      rw [neg_mul, Real.exp_neg, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one h₁
        (by simpa [add_comm] using Real.add_one_le_exp (x * t))
    _ = 1 - (x * t) / (1 + x * t) := by
      field_simp
      ring
    _ ≤ 1 - (x * t) / (1 + x) := by
      have hden : 1 + x * t ≤ 1 + x := by
        linarith [mul_le_of_le_one_right hx ht.2]
      exact sub_le_sub_left (div_le_div_of_nonneg_left hxt h₁ hden) _
    _ = 1 - (x / (1 + x)) * t := by rw [div_mul_eq_mul_div]

/-- Rational upper bound for the heat average, with equality at `x = 0`. -/
theorem integral_exp_neg_mul_le {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..1, Real.exp (-x * t)) ≤ (1 + x / 2) / (1 + x) := by
  let c := x / (1 + x)
  have hExp : Continuous (fun t : ℝ => Real.exp (-x * t)) := by fun_prop
  have hLin : Continuous (fun t : ℝ => 1 - c * t) := by fun_prop
  have hMul : Continuous (fun t : ℝ => c * t) := by fun_prop
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 1 - c * t :=
      intervalIntegral.integral_mono_on zero_le_one (hExp.intervalIntegrable _ _)
        (hLin.intervalIntegrable _ _) (fun _ ht => exp_neg_mul_le_line hx ht)
    _ = (1 + x / 2) / (1 + x) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hMul.intervalIntegrable _ _), integral_one, intervalIntegral.integral_const_mul, integral_id]
      dsimp [c]
      have denom : 0 < 1 + x := by positivity
      field_simp [denom.ne']
      ring

end Navier.Stokes3Analytic.Observation.HeatWeight

/-- info: 'Navier.Stokes3Analytic.Observation.HeatWeight.peak_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatWeight.peak_zero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatWeight.le_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatWeight.le_peak

/-- info: 'Navier.Stokes3Analytic.Observation.HeatWeight.le_of_peak_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatWeight.le_of_peak_enclosure

/-- info: 'Navier.Stokes3Analytic.Observation.HeatWeight.integral_exp_neg_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatWeight.integral_exp_neg_mul_le
