import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSpectrum

/-! # The exterior spectrum for a physical annulus

Each frozen exterior derivative has trace zero in every orthonormal
basis. The choice among three dyadic radii applies to the actual
signed sum of these derivatives with no assumption of nonvanishing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHarmonic

open RayPruneSectionJet RayPruneSection RayPruneSectionSpectrum
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : ℝ}

theorem source (c p : Space) (E : OrthonormalBasis (Fin 3) ℝ Space) :
    ∑ i, ⟪jet c p c (E i),E i⟫ = 0 := by
  have term (i : Fin 3) :
      ⟪jet c p c (E i),E i⟫ = 1/dist c p^3 - 3/dist c p^5 * ‖⟪E i,p-c⟫‖^2 := by
    rw [identity,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,E.norm_eq_one,show c-p = -(p-c) by abel,
      inner_neg_left,real_inner_comm (p-c) (E i),Real.norm_eq_abs,sq_abs]
    ring
  simp only [term,Finset.sum_sub_distrib,← Finset.mul_sum,E.sum_sq_norm_inner_right,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← dist_eq_norm p c,
    dist_comm p c]
  by_cases nz : dist c p = 0
  · simp [nz]
  field_simp
  norm_num

theorem exterior (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ)
    (E : OrthonormalBasis (Fin 3) ℝ Space) : ∑ i, ⟪outer p q c R (E i),E i⟫ = 0 := by
  simp only [outer,sum_apply,sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : 2 * dist c (p j) ≤ R
  · simp [h]
  simp only [if_neg h,smul_apply,real_inner_smul_left,← Finset.mul_sum,source,mul_zero]

theorem alternative (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ)
    (nz : a ≠ 0) :
    let D := (outer p q c R).toLinearMap
    Gain D a ∨ Gain D (a/8) ∨ Gain D (a/64) :=
  one (D := (outer p q c R).toLinearMap) (symmetric p q c R) (exterior p q c R) nz

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHarmonic
