import Max.Hypotheses.PolyMax.Height.Peak.Limit

/-! # Nonzero extremal values have a uniform positive lower bound

In the relation extracted from the lowest gradient degree, compare
the least power of the value with the sum of all higher powers.
-/

namespace Max.Hypotheses.PolyMax.Height.Peak

open MvPolynomial Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem abs_coeff (Q : Poly (Option ι)) (e : Exponent ι) :
    |((Q.coeff e : ℤ) : ℝ)| = ((Q.coeff e).natAbs : ℝ) := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem lower {Q : Poly (Option ι)} {y : ℝ} (nz : Q ≠ 0)
    (hy : y ≠ 0) (h : Along Q y) : 1 ≤ (weight Q : ℝ) * |y| := by
  classical
  obtain ⟨S,nonempty,sub,inj,zero⟩ := row nz h
  obtain ⟨u,hu,low⟩ := S.exists_min_image (fun e => e none) nonempty
  have one : 1 ≤ (Q.coeff u).natAbs :=
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp (sub hu))
  by_cases big : 1 ≤ |y|
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast one.trans (coeff_le_weight Q u)) big
  let f (e : Exponent ι) := ((Q.coeff e : ℤ) : ℝ) * y^(e none)
  have lead : f u = -∑ e ∈ S.erase u, f e := eq_neg_of_add_eq_zero_left
    ((add_sum_erase S f hu).trans zero)
  have small (e) (he : e ∈ S.erase u) :
      |f e| ≤ ((Q.coeff e).natAbs : ℝ) * (|y| * |y|^(u none)) := by
    obtain ⟨ne,mem⟩ := mem_erase.mp he
    have lt : u none < e none := (low e mem).lt_of_ne fun eq => ne (inj mem hu eq.symm)
    dsimp only [f]
    rw [abs_mul,abs_coeff,abs_pow,← pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg y) (not_le.mp big).le lt) (Nat.cast_nonneg _)
  apply (mul_le_mul_iff_of_pos_right (pow_pos (abs_pos.mpr hy) (u none))).mp
  calc
    _ ≤ |f u| := by
      dsimp only [f]
      rw [abs_mul,abs_coeff,abs_pow]
      gcongr
      exact_mod_cast one
    _ = |∑ e ∈ S.erase u, f e| := by rw [lead,abs_neg]
    _ ≤ ∑ e ∈ S.erase u, |f e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ S.erase u, ((Q.coeff e).natAbs : ℝ) * (|y| * |y|^(u none)) := sum_le_sum small
    _ ≤ _ := by
      rw [← sum_mul,mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast sum_le_weight Q (S.erase u)

end
end Max.Hypotheses.PolyMax.Height.Peak
