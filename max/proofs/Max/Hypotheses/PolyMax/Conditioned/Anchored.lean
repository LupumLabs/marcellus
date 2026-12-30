import Max.Hypotheses.PolyMax.Conditioned.Approximation.Series

/-! # Relative inverse-cube approximation exact at one

Correct the constant term so that the polynomial takes the value one
at one. The error now involves a difference of tails. A geometric
comparison of powers bounds this difference by the change in argument
times a tail evaluated at 99/100.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open InvCube

set_option autoImplicit false
noncomputable section

private theorem power_difference {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (lx : x ≤ 95/96) (lb : b ≤ 95/96) (k : ℕ) :
    |x^k - b^k| ≤ 2400 * |x - b| * (99/100)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1) - b^(k+1) = (x^k - b^k)*x + (x - b)*b^k by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (pow_nonneg hb k)]
    calc
      _ ≤ 2400 * |x - b| * (99/100)^k * (95/96) + |x - b| * (99/100)^k :=
        add_le_add (mul_le_mul ih lx hx (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (by linarith) _) (abs_nonneg _))
      _ = _ := by ring

private theorem tail_difference (N : ℕ) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (lx : x ≤ 95/96) (lb : b ≤ 95/96) :
    |(value x - truncation N x) - (value b - truncation N b)| ≤
      2400 * |x - b| * ((768/775)^N * 32768) := by
  have big : value (1023/1024) = 32768 := by
    rw [value, show (1 : ℝ)-1023/1024 = (1/32)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have bound := tail_bound N (x := 99/100) (y := 1023/1024) (r := 768/775)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [big] at bound
  rw [← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans bound)
    (by positivity : 0 ≤ 2400 * |x - b|))
  apply ((tail N hx (by linarith)).sub (tail N hb (by linarith))).norm_le_of_bounded
    ((tail N (x := 99/100) (by norm_num) (by norm_num)).mul_left _)
  intro j
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (coeff_pos _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (power_difference hx hb lx lb _) (coeff_pos _).le

private def corrected (N : ℕ) : Polynomial ℝ :=
  inverseCube N - Polynomial.C ((inverseCube N).eval 1) + 1

private theorem corrected_degree (N : ℕ) : (corrected N).natDegree ≤ N := by
  open Polynomial in
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (degree_bound N) (by simp))) (by simp))

private theorem corrected_error (N : ℕ) {z : ℝ} (lo : 1/8 ≤ z) (hi : z ≤ 12) :
    |(Real.sqrt z)^3 * (corrected N).eval z - 1| ≤
      ((768/775)^N * 2^23) * |z - 1| := by
  let x := 1-z/12
  let b : ℝ := 1-1/12
  have pos : 0 < z := by linarith
  have id : 1 - (Real.sqrt z)^3 * (corrected N).eval z =
      (Real.sqrt z)^3 / (Real.sqrt 12)^3 *
        ((value x - truncation N x) - (value b - truncation N b)) := by
    unfold corrected x b
    rw [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_one,
      eval_inverseCube, eval_inverseCube, value_scaled pos, value_scaled (by norm_num : (0 : ℝ) < 1),
      Real.sqrt_one, one_pow, div_one]
    field_simp
    ring
  have le : (Real.sqrt z)^3 / (Real.sqrt 12)^3 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt hi) 3)
  rw [abs_sub_comm, id, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (Real.sqrt z)^3 / (Real.sqrt 12)^3)]
  refine (mul_le_of_le_one_left (abs_nonneg _) le).trans ?_
  refine (tail_difference N (x := x) (b := b) (by unfold x; linarith) (by unfold b; norm_num)
    (by unfold x; linarith) (by unfold b; norm_num)).trans ?_
  rw [show x - b = -(z - 1)/12 by unfold x b; ring, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have h : (0 : ℝ) ≤ (768/775)^N * |z - 1| := by positivity
  linarith

/-- Relative inverse-cube approximation with a prescribed zero of the error
at the reference squared distance. The degree increases by 77 per bit. -/
theorem approximate_anchored_degree (L : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 77 * (L+23) ∧
      ∀ z : ℝ, 1/8 ≤ z → z ≤ 12 →
        |(Real.sqrt z)^3 * P.eval z - 1| ≤ ((2 : ℝ)^L)⁻¹ * |z - 1| := by
  refine ⟨_, corrected_degree _, fun z lo hi => (corrected_error _ lo hi).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h : (768/775 : ℝ)^77 ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h (L+23))
    (by positivity : 0 ≤ (2 : ℝ)^23)).trans ?_
  rw [pow_add, mul_assoc, inv_pow, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]

/-- Uniform linear degree cost for anchored approximation. -/
theorem approximate_anchored :
    ∃ C : ℕ, ∀ L : ℕ, ∃ P : Polynomial ℝ, P.natDegree ≤ C * (L+1) ∧
      ∀ z : ℝ, 1/8 ≤ z → z ≤ 12 →
        |(Real.sqrt z)^3 * P.eval z - 1| ≤ ((2 : ℝ)^L)⁻¹ * |z - 1| := by
  refine ⟨1771,fun L => ?_⟩
  obtain ⟨P,deg,err⟩ := approximate_anchored_degree L
  exact ⟨P, deg.trans (by omega), err⟩

end
end Max.Hypotheses.PolyMax.Conditioned
