import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! # Positive inverse-cube series and comparison of its tails -/

namespace Max.Hypotheses.PolyMax.Conditioned.InvCube

open Polynomial Finset

set_option autoImplicit false
noncomputable section

def coeff (j : ℕ) : ℝ := Ring.multichoose (3/2 : ℝ) j

theorem coeff_pos (j : ℕ) : 0 < coeff j := by
  unfold coeff
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (3/2 : ℝ) (j+1)
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul,
      ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer] at h
    simp only [nsmul_eq_mul,Polynomial.smeval_add,Polynomial.smeval_X,
      Polynomial.smeval_natCast] at h
    exact pos_of_mul_pos_right (h.symm ▸ mul_pos (mul_pos (by positivity) ih)
      (by positivity) : 0 < ((j+1).factorial : ℝ) * Ring.multichoose (3/2 : ℝ) (j+1))
      (by positivity)

def value (x : ℝ) := 1 / (Real.sqrt (1-x))^3

private theorem expansion {x : ℝ} (lt : |x| < 1) :
    HasSum (fun j => coeff j * x^j) (value x) := by
  have mem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs]
    exact lt
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (3/2)).hasSum mem
  have e (j : ℕ) : Ring.choose ((3/2 : ℝ)+j-1) j = coeff j := by
    rw [Ring.choose, show (3/2 : ℝ)+j-1-j+1 = 3/2 by ring]
    rfl
  have lt := (le_abs_self x).trans_lt lt
  unfold value
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (sub_nonneg.mpr lt.le),
    show (1/2 : ℝ) * ((3 : ℕ) : ℝ) = 3/2 by norm_num]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, e, zero_add] using h

def truncation (N : ℕ) (x : ℝ) := ∑ j ∈ range N, coeff j * x^j

/-- The series and its tails also apply above the normalization point. -/
theorem tail_abs (N : ℕ) {x : ℝ} (lt : |x| < 1) :
    HasSum (fun j => coeff (j+N) * x^(j+N)) (value x - truncation N x) := by
  rw [hasSum_nat_add_iff (f := fun j => coeff j * x^j) N, truncation, sub_add_cancel]
  exact expansion lt

theorem tail (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (lt : x < 1) :
    HasSum (fun j => coeff (j+N) * x^(j+N)) (value x - truncation N x) :=
  tail_abs N (by rwa [abs_of_nonneg hx])

/-- Bound the remainder for signed increments by a positive series. -/
theorem tail_bound_abs (N : ℕ) {x y r : ℝ} (hy : 0 ≤ y)
    (lt : y < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (le : |x| ≤ r*y) :
    |value x - truncation N x| ≤ r^N * value y := by
  have xy := le.trans (mul_le_of_le_one_left hy hr')
  have nonneg : 0 ≤ truncation N y := sum_nonneg fun j _ =>
    mul_nonneg (coeff_pos j).le (pow_nonneg hy _)
  rw [← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_self (value y) nonneg) (pow_nonneg hr N))
  apply (tail_abs N (xy.trans_lt lt)).norm_le_of_bounded ((tail N hy lt).mul_left _)
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coeff_pos _), abs_pow,
    mul_left_comm (r^N)]
  refine mul_le_mul_of_nonneg_left ?_ (coeff_pos _).le
  rw [pow_add, pow_add, mul_left_comm, ← mul_pow]
  have hx := abs_nonneg x
  exact mul_le_mul (pow_le_pow_left₀ hx xy _) (pow_le_pow_left₀ hx le _)
    (pow_nonneg hx _) (pow_nonneg hy _)

theorem tail_bound (N : ℕ) {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lt : y < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (le : x ≤ r*y) :
    |value x - truncation N x| ≤ r^N * value y :=
  tail_bound_abs N hy lt hr hr' (by rwa [abs_of_nonneg hx])

def inverseCube (N : ℕ) : ℝ[X] :=
  C ((Real.sqrt 12 ^ 3)⁻¹) *
    ∑ j ∈ range N, C (coeff j) * (1 - C (1/12 : ℝ) * X)^j

theorem degree_bound (N : ℕ) : (inverseCube N).natDegree ≤ N := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
  have le : (1 - C (1/12 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left j le).trans (by simpa using (mem_range.mp hj).le)

theorem value_scaled {z : ℝ} (hz : 0 < z) (a : ℝ) :
    value (1-z/a) = (Real.sqrt a)^3 / (Real.sqrt z)^3 := by
  rw [value, sub_sub_cancel, Real.sqrt_div hz.le, div_pow, one_div, inv_div]

theorem eval_inverseCube (N : ℕ) (z : ℝ) :
    (inverseCube N).eval z = (Real.sqrt 12 ^ 3)⁻¹ * truncation N (1-z/12) := by
  simp only [inverseCube, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_one,
    eval_X, show 1/12 * z = z/12 by ring]
  rfl

end
end Max.Hypotheses.PolyMax.Conditioned.InvCube
