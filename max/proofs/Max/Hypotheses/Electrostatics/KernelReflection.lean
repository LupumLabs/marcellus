import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Summing the reflected multipliers

After scaling by t, every nonconstant coefficient has the same geometric
majorant. Use the derivative estimate up to tL/256 and the bandwidth
estimate thereafter. No lower bound on t is needed.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Real Finset
set_option autoImplicit false
noncomputable section

private theorem factorial_bound (n : ℕ) :
    (n : ℝ) ^ n / n.factorial ≤ 3 ^ n := by
  have h := Real.pow_div_factorial_le_exp n (by positivity) n
  exact h.trans (by
    rw [show (n : ℝ) = (n : ℝ) * 1 from (mul_one _).symm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le n)

private theorem high {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (small : 32*x ≤ k) :
    x ^ (2*k) / (2*k).factorial ≤ (1/256 : ℝ)^k := by
  have h : x ≤ (2*k : ℕ) / (64 : ℝ) := by push_cast; linarith
  calc
    _ ≤ ((2*k : ℕ) / (64 : ℝ))^(2*k) / (2*k).factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h _) (by positivity)
    _ = ((2*k : ℕ) : ℝ)^(2*k) / (2*k).factorial / 64^(2*k) := by
      rw [div_pow, div_right_comm]
    _ ≤ (3 : ℝ)^(2*k) / 64^(2*k) := div_le_div_of_nonneg_right (factorial_bound _) (by positivity)
    _ ≤ _ := by
      rw [← div_pow, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

private theorem low {X : ℝ} {k : ℕ} (large : 256 * (k : ℝ) ≤ X) :
    4 ^ k * (100 * (↑(2*k : ℕ) : ℝ)) ^ (2*k) * exp (-X/8) / (2*k).factorial ≤
      (1/256 : ℝ)^k := by
  have decay : exp (-X/8) ≤ ((2:ℝ)^32)⁻¹ ^ k := by
    rw [inv_pow, ← pow_mul, neg_div, Real.exp_neg, inv_le_inv₀
      (by positivity) (by positivity)]
    calc
      _ ≤ (exp 1)^(32*k) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith
  rw [mul_pow, mul_div_right_comm, mul_div_assoc (4 ^ k), mul_div_assoc (100 ^ (2*k))]
  calc
    _ ≤ 4 ^ k * (100 ^ (2*k) * (3 : ℝ) ^ (2*k)) * ((2:ℝ)^32)⁻¹ ^ k :=
      mul_le_mul (by gcongr; exact factorial_bound _) decay (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow, pow_mul, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

/-- The signed coefficients pair the outer functional with each harmonic
layer of the product. Here x is t times the shifted degree and X is tL. -/
theorem reflection_bound {ι : Type*} [Fintype ι] {c x : ι → ℝ} {X : ℝ}
    (band : ∀ i, 0 ≤ x i ∧ 8192 * x i ≤ X)
    (energy : ∑ i, |c i| ≤ 4) (zero : ∑ i, c i = 0)
    (words : ∀ k : ℕ, 0 < k → 256 * (k : ℝ) ≤ X →
      |∑ i, c i * x i ^ (2*k)| ≤
        4 * (4 ^ k * (100 * (↑(2*k : ℕ) : ℝ)) ^ (2*k) * exp (-X/8))) :
    |∑ i, c i * cosh (x i)| ≤ 4/255 := by
  let a (k : ℕ) := ∑ i, c i * (x i ^ (2*k) / (2*k).factorial)
  have sum : HasSum a (∑ i, c i * cosh (x i)) :=
    hasSum_sum fun i _ => (Real.hasSum_cosh (x i)).mul_left (c i)
  have rest : HasSum (fun k => a (k+1)) (∑ i, c i * cosh (x i)) := by
    rw [hasSum_nat_add_iff, Finset.sum_range_one, show a 0 = 0 by simp [a, zero], add_zero]
    exact sum
  have bound (k : ℕ) (hk : 0 < k) : |a k| ≤ 4 * (1/256 : ℝ)^k := by
    rcases le_total (256 * (k : ℝ)) X with h | h
    · simp only [a, ← mul_div_assoc, ← Finset.sum_div, abs_div,
        abs_of_nonneg (Nat.cast_nonneg (2*k).factorial : (0:ℝ) ≤ _)]
      exact (div_le_div_of_nonneg_right (words k hk h) (by positivity)).trans
        (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (low h) (by norm_num))
    · apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right energy (by positivity :
        0 ≤ (1/256 : ℝ)^k))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := (band i).1
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x i ^ (2*k) / (2*k).factorial)]
      exact mul_le_mul_of_nonneg_left (high hi (by linarith [(band i).2])) (abs_nonneg _)
  have major := (hasSum_geometric_of_lt_one (r := (1/256 : ℝ))
    (by norm_num) (by norm_num)).mul_left (4 * (1/256 : ℝ))
  have h := rest.norm_le_of_bounded major (fun k => by
    rw [Real.norm_eq_abs]
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using bound (k+1) (by omega))
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by norm_num)

private theorem reflect (t l : ℝ) :
    exp (t*l) + exp (-t) * exp (-(t*l)) =
      2 * exp (-t/2) * cosh (t*(l+1/2)) := by
  rw [cosh_eq, ← Real.exp_add]
  have a : t*l = -t/2 + t*(l+1/2) := by ring
  have b : -t + -(t*l) = -t/2 + -(t*(l+1/2)) := by ring
  rw [b, a, Real.exp_add, Real.exp_add]
  ring

/-- Reflection for any cutoff. Both evaluations of the unextended test vanish. -/
theorem reflected_sum {D : ℕ} {t : ℝ} {c d : Fin (D+1) → ℝ}
    (outer : ∑ i, c i = 0) (inner : ∑ i, d i = 0)
    (balance : ∀ i, i.val ≠ 0 → c i + exp (-(t*i.val)) * d i = 0) :
    (∑ i, exp (-(t*i.val)) * d i) + exp (-t) * (∑ i, exp (-(t*i.val)) * c i) =
      2 * exp (-t/2) * ∑ i, c i * cosh (t*(i.val+1/2)) := by
  have cancel (i : Fin (D+1)) :
      exp (t*i.val) * c i + d i = c i + exp (-(t*i.val)) * d i := by
    by_cases h : i.val = 0
    · simp [h]
    have eq := congrArg (exp (t*i.val) * ·) (balance i h)
    rw [mul_add, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, mul_zero] at eq
    rw [eq, balance i h]
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => cancel i)
  rw [sum_add_distrib, sum_add_distrib, inner, outer, add_zero, zero_add] at eq
  rw [← eq, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  linear_combination c i * reflect t i.val

/-- At layer i, c and d are the outer and inner evaluations before
radial extension. Only the constant layer can have a nonzero sum.
The forward lower bound also accommodates a square-positive residual. -/
theorem response_lt_half {q : ℕ} {t L : ℝ} (ht : 0 ≤ t)
    (width : 8192 * (4 * (q : ℝ) + 1/2) ≤ L)
    {c d : Fin (4*q+1) → ℝ} (outer : ∑ i, c i = 0) (inner : ∑ i, d i = 0)
    (balance : ∀ i, i.val ≠ 0 → c i + exp (-(t*i.val)) * d i = 0)
    (forward : -(3/8) ≤ ∑ i, exp (-(t*i.val)) * c i)
    (energy : ∑ i, |c i| ≤ 4)
    (words : ∀ k : ℕ, 0 < k → 256 * (k : ℝ) ≤ t*L →
      |∑ i, c i * (t*(i.val+1/2)) ^ (2*k)| ≤
        4 * (4 ^ k * (100 * (↑(2*k : ℕ) : ℝ)) ^ (2*k) * exp (-(t*L)/8))) :
    ∑ i, exp (-(t*i.val)) * d i < 1/2 := by
  have band (i : Fin (4*q+1)) :
      0 ≤ t*(i.val+1/2) ∧ 8192 * (t*(i.val+1/2)) ≤ t*L := by
    refine ⟨by positivity, ?_⟩
    rw [mul_left_comm]
    have hi : (i.val : ℝ) ≤ 4*q := by exact_mod_cast (show i.val ≤ 4*q by omega)
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  have bound := (abs_le.mp (reflection_bound band energy outer words)).2
  have id := reflected_sum outer inner balance
  have le := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2 * exp (-t/2) by positivity)
  have h₁ := Real.exp_le_one_iff.mpr (show -t/2 ≤ 0 by linarith)
  have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  linarith only [le, id, h₁, h₂, mul_le_mul_of_nonneg_left forward (Real.exp_pos (-t)).le]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
