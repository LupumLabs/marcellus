import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Profile

/-! # Comparing the derivative at a root with zero weight sum

Each source contributes a scalar matrix and a rank-one projection.
The scalar matrices sum to zero, and a fixed projection may also be
subtracted from every summand.
-/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Record Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem unit (off : ∀ i, x ≠ p i) (i : Fin n) : ‖axis p x i‖ = 1 := by
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (off i))
  rw [axis,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,inv_mul_cancel₀ pos.ne']

private def projection (u v : Space) := ⟪u,v⟫ • u

private theorem diff {u w : Space} (a : ‖u‖ = 1) (b : ‖w‖ = 1) (v : Space) :
    ‖projection u v - projection w v‖ ≤ 2 * ‖u-w‖ * ‖v‖ := by
  have eq : projection u v - projection w v = ⟪u-w,v⟫ • u + ⟪w,v⟫ • (u-w) := by
    rw [projection,projection,inner_sub_left,sub_smul,smul_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,a,mul_one]
  have h := abs_real_inner_le_norm w v
  rw [b,one_mul] at h
  nlinarith only [abs_real_inner_le_norm (u-w) v,mul_le_mul_of_nonneg_right h (norm_nonneg (u-w))]

private theorem subtract (h : Exceptional p q x) (j : Fin n) (v : Space) :
    jacobian p q x v = (-3:ℝ) • ∑ i, weight p q x i •
      (projection (axis p x i) v - projection (axis p x j) v) := by
  have zero (w : Space) : ∑ i, weight p q x i • w = 0 := by
    rw [← sum_smul,h.2,zero_smul]
  rw [jacobian_apply,sum_sub_distrib]
  change (∑ i, weight p q x i • v) - _ = _
  simp only [smul_sub,sum_sub_distrib,zero,zero_sub,sub_zero,neg_smul,neg_inj]
  rw [Finset.smul_sum]
  rw [← sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_sub,projection,axis,real_inner_smul_left,smul_smul,smul_smul,smul_smul,weight,dist_eq_norm]
  congr 1
  have := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.1.1 i))
  field_simp

/-- At any exceptional root a common direction controls the entire
Jacobian by the unsigned weighted spread around it. -/
theorem jacobian_spread (h : Exceptional p q x) (j : Fin n) :
    ‖jacobian p q x‖ ≤ 6 * ∑ i, mass p q x i * ‖axis p x i - axis p x j‖ := by
  have nn (i) : 0 ≤ mass p q x i * ‖axis p x i - axis p x j‖ := by unfold mass; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => nn i)) fun v => ?_
  rw [subtract h j,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [mul_assoc,sum_mul,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs,weight,dist_eq_norm,abs_div,
    abs_of_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h.1.1 i))) _),mass]
  have le := diff (unit h.1.1 i) (unit h.1.1 j) v
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
    (by positivity : 0 ≤ |q i| / ‖x-p i‖^3)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
