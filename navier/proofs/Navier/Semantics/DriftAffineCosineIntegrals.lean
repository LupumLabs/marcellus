import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact integrals for the mixed-boundary spectral Gram matrix. -/

namespace Navier.Semantics.DriftAffineCosineIntegrals

open Real MeasureTheory

set_option autoImplicit false

private theorem weighted_cos {k : ℝ} (nonzero : k ≠ 0) :
    (∫ x in (0 : ℝ)..1, x * cos (k * x)) =
      sin k / k + (cos k - 1) / k ^ 2 := by
  let primitive : ℝ → ℝ := fun x => x * sin (k * x) / k + cos (k * x) / k ^ 2
  have deriv (x : ℝ) : HasDerivAt primitive (x * cos (k * x)) x := by
    have scale := (hasDerivAt_id x).const_mul k
    refine ((((hasDerivAt_id x).mul scale.sin).div_const k).add
      (scale.cos.div_const (k ^ 2))).congr_deriv ?_
    dsimp
    field_simp
    ring
  have cont : Continuous (fun x : ℝ => x * cos (k * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x) (cont.intervalIntegrable 0 1)]
  dsimp [primitive]
  simp only [mul_one, mul_zero, sin_zero, cos_zero, zero_div, zero_add]
  ring

private theorem weighted_int_mode (k : ℤ) :
    (∫ x in (0 : ℝ)..1, x * cos ((k : ℝ) * Real.pi * x)) =
      if k = 0 then 1 / 2 else ((-1 : ℝ) ^ k - 1) / ((k : ℝ) * Real.pi) ^ 2 := by
  by_cases zero : k = 0
  · subst k
    simp [integral_id]
  · rw [if_neg zero, weighted_cos (mul_ne_zero (by exact_mod_cast zero) pi_ne_zero),
      sin_int_mul_pi, cos_int_mul_pi, zero_div, zero_add]

/-- Product-to-sum uses the difference and the sum integer modes. -/
theorem weighted_cos_pair (m n : ℕ) :
    let weight : ℤ → ℝ := fun k =>
      if k = 0 then 1 / 2 else ((-1 : ℝ) ^ k - 1) / ((k : ℝ) * Real.pi) ^ 2
    (∫ x in (0 : ℝ)..1,
      x * cos (((m : ℝ) + 1 / 2) * Real.pi * x) * cos (((n : ℝ) + 1 / 2) * Real.pi * x)) =
      (weight ((m : ℤ) - n) + weight ((m : ℤ) + n + 1)) / 2 := by
  dsimp
  let mode : ℤ → ℝ → ℝ := fun k x => x * cos ((k : ℝ) * Real.pi * x)
  have terms (k : ℤ) : IntervalIntegrable (mode k) volume 0 1 :=
    (show Continuous (mode k) by dsimp [mode]; fun_prop).intervalIntegrable _ _
  calc
    _ = ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * (mode ((m : ℤ) - n) x + mode ((m : ℤ) + n + 1) x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [mode, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [← show ((m : ℝ) + 1 / 2) * Real.pi * x - ((n : ℝ) + 1 / 2) * Real.pi * x =
        ((m : ℝ) - n) * Real.pi * x by ring,
        ← show ((m : ℝ) + 1 / 2) * Real.pi * x + ((n : ℝ) + 1 / 2) * Real.pi * x =
          ((m : ℝ) + n + 1) * Real.pi * x by ring, ← mul_add, ← two_mul_cos_mul_cos]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (terms _) (terms _)]
      simp only [mode, weighted_int_mode]
      ring

theorem weighted_cos_pair_coeff (m n : ℕ) :
    (∫ x in (0 : ℝ)..1,
      x * cos (((m : ℝ) + 1 / 2) * Real.pi * x) * cos (((n : ℝ) + 1 / 2) * Real.pi * x)) =
      if m = n then 1 / 4 - 1 / (Real.pi ^ 2 * (2 * (n : ℝ) + 1) ^ 2)
      else if (m + n) % 2 = 1 then -1 / (Real.pi ^ 2 * ((m : ℝ) - n) ^ 2)
      else -1 / (Real.pi ^ 2 * ((m : ℝ) + n + 1) ^ 2) := by
  rw [weighted_cos_pair]
  dsimp only
  have hsum : (m : ℤ) + n + 1 ≠ 0 := by omega
  rw [if_neg hsum, neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
  by_cases same : m = n
  · subst m
    have odd : ¬ Even ((n : ℤ) + n + 1) := by rw [Int.even_iff]; omega
    simp only [sub_self, if_true, if_neg odd, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  · have diff : (m : ℤ) - n ≠ 0 := by omega
    rw [if_neg diff, if_neg same]
    by_cases odd : (m + n) % 2 = 1
    · have a : ¬ Even ((m : ℤ) - n) := by rw [Int.even_iff]; omega
      have b : Even ((m : ℤ) + n + 1) := by rw [Int.even_iff]; omega
      simp only [if_neg a, if_pos b, if_pos odd, Int.cast_sub, Int.cast_natCast, sub_self,
        zero_div, add_zero]
      ring
    · have a : Even ((m : ℤ) - n) := by rw [Int.even_iff]; omega
      have b : ¬ Even ((m : ℤ) + n + 1) := by rw [Int.even_iff]; omega
      simp only [if_pos a, if_neg b, if_neg odd, Int.cast_add, Int.cast_natCast, Int.cast_one,
        sub_self, zero_div, zero_add]
      ring

/-- Half-integer eigenfunctions have signed mass determined by their mode parity. -/
theorem cosine_mass (n : ℕ) :
    (∫ x in (0 : ℝ)..1, cos (((n : ℝ) + 1 / 2) * Real.pi * x)) =
      (2 / Real.pi) * ((-1 : ℝ) ^ n / (2 * n + 1)) := by
  let k := ((n : ℝ) + 1 / 2) * Real.pi
  have kpos : 0 < k := by dsimp [k]; positivity
  have deriv (x : ℝ) : HasDerivAt (fun x => sin (k * x) / k) (cos (k * x)) x := by
    refine (((hasDerivAt_id x).const_mul k).sin.div_const k).congr_deriv ?_
    dsimp
    simpa only [mul_one] using mul_div_cancel_right₀ (cos (k * x)) kpos.ne'
  have cont : Continuous (fun x : ℝ => cos (k * x)) := by fun_prop
  change (∫ x in (0 : ℝ)..1, cos (k * x)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x) (cont.intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, sin_zero, zero_div, sub_zero]
  rw [show k = Real.pi / 2 + n * Real.pi by dsimp [k]; ring, sin_add_nat_mul_pi, sin_pi_div_two,
    mul_one]
  have den : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

end Navier.Semantics.DriftAffineCosineIntegrals

/-- info: 'Navier.Semantics.DriftAffineCosineIntegrals.weighted_cos_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineCosineIntegrals.weighted_cos_pair

/-- info: 'Navier.Semantics.DriftAffineCosineIntegrals.weighted_cos_pair_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineCosineIntegrals.weighted_cos_pair_coeff

/-- info: 'Navier.Semantics.DriftAffineCosineIntegrals.cosine_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineCosineIntegrals.cosine_mass
