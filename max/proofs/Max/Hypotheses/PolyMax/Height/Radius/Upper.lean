import Max.Hypotheses.PolyMax.Height.Peak.Limit

/-! # An upper bound for a limiting polynomial value

Take the largest exponent in the univariate relation extracted from
all rays. The leading nonzero coefficient is an integer, so the sum
of the absolute coefficients already bounds the absolute value.
-/

namespace Max.Hypotheses.PolyMax.Height.Radius

open Finset Peak

set_option autoImplicit false

private theorem abs_coeff {ι : Type} (Q : Poly (Option ι)) (e : Exponent ι) :
    |((Q.coeff e : ℤ) : ℝ)| = ((Q.coeff e).natAbs : ℝ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem upper {ι : Type} [Fintype ι] {Q : Poly (Option ι)} {y : ℝ}
    (nz : Q ≠ 0) (h : Along Q y) : |y| ≤ weight Q := by
  classical
  obtain ⟨S, ne, sub, inj, zero⟩ := row nz h
  obtain ⟨u, hu, top⟩ := S.exists_max_image (fun e => e none) ne
  have one : 1 ≤ (Q.coeff u).natAbs :=
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp (sub hu))
  by_cases big : 1 ≤ |y|
  swap
  · exact (lt_of_not_ge big).le.trans (by exact_mod_cast one.trans (coeff_le_weight Q u))
  let f (e : Exponent ι) := ((Q.coeff e : ℤ) : ℝ) * y^(e none)
  have lead : f u = -∑ e ∈ S.erase u, f e := eq_neg_of_add_eq_zero_left
    ((add_sum_erase S f hu).trans zero)
  have small (e) (he : e ∈ S.erase u) :
      |f e| * |y| ≤ ((Q.coeff e).natAbs : ℝ) * |y|^(u none) := by
    obtain ⟨neq, mem⟩ := mem_erase.mp he
    have lt : e none < u none := (top e mem).lt_of_ne fun eq => neq (inj mem hu eq)
    dsimp only [f]
    rw [abs_mul, abs_coeff, abs_pow, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ big lt) (Nat.cast_nonneg _)
  apply (mul_le_mul_iff_of_pos_right (pow_pos (zero_lt_one.trans_le big) (u none))).mp
  calc
    _ ≤ |f u| * |y| := by
      dsimp only [f]
      rw [mul_comm, abs_mul, abs_coeff, abs_pow]
      have hc : (1 : ℝ) ≤ (Q.coeff u).natAbs := by exact_mod_cast one
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hc) (abs_nonneg _)
    _ = |∑ e ∈ S.erase u, f e| * |y| := by rw [lead, abs_neg]
    _ ≤ (∑ e ∈ S.erase u, |f e|) * |y| :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ e ∈ S.erase u, ((Q.coeff e).natAbs : ℝ) * |y|^(u none) :=
      by rw [sum_mul]; exact sum_le_sum small
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast sum_le_weight Q (S.erase u)

end Max.Hypotheses.PolyMax.Height.Radius
