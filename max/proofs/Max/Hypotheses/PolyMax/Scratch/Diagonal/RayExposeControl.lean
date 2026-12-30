import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFrame

/-! # Perturbing both endpoint kernel vectors at once

The zero of the mixed scalar forces the normalized chord into the
model plane's prescribed band. The same calculation on every point
of the chord keeps its projected second derivative strictly positive.
No restriction is placed on the direction of the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeControl

open RayExposeFrame Resolution.BranchCuspImplicit Resolution.BranchCuspTensor
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y v a w t : Space} {M : Model}

theorem estimate (C : Bilinear) (a v w : Space) :
    |⟪a,C v w⟫| ≤ ‖a‖ * (‖C‖ * ‖v‖ * ‖w‖) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((C v).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (C.le_opNorm v) (norm_nonneg _))) (norm_nonneg _))

theorem cost (h : Close M p q x) (va : ‖a‖ = 1) (vv : ‖v‖ = 1) (vw : ‖w‖ = 1)
    (da : ‖a-M.e‖ ≤ M.α) (dw : ‖w-t‖ ≤ M.α) :
    |⟪a,H p q x v w⟫ - ⟪M.e,M.K v t⟫| ≤ M.b := by
  let g := H p q x - M.K
  have j := estimate g a v w
  have k := estimate M.K (a-M.e) v w
  have l := estimate M.K M.e v (w-t)
  rw [va,vv,vw,one_mul,mul_one,mul_one] at j
  rw [vv,vw,mul_one,mul_one] at k
  rw [M.unit,vv,one_mul,mul_one] at l
  have eq : ⟪a,H p q x v w⟫ - ⟪M.e,M.K v t⟫ =
      ⟪a,g v w⟫ + ⟪a-M.e,M.K v w⟫ + ⟪M.e,M.K v (w-t)⟫ := by
    simp only [g,_root_.sub_apply,inner_sub_left,inner_sub_right,map_sub]
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add j k)) l).trans
  have hg : 2 * ‖g‖ ≤ M.b := h.2
  linarith only [hg,M.small,mul_le_mul_of_nonneg_right da (norm_nonneg M.K),
    mul_le_mul_of_nonneg_left dw (norm_nonneg M.K)]

theorem strict (hx : Close M p q x) (hy : Close M p q y)
    (va : ‖a‖ = 1) (vw : ‖w‖ = 1)
    (da : ‖a-M.e‖ ≤ M.α) (dw : ‖w-M.e‖ ≤ M.α) (nz : v ≠ 0)
    (zero : ⟪a,H p q x v w⟫ = 0) :
    0 < ⟪a,H p q y v v⟫ := by
  let u := NormedSpace.normalize v
  have unit : ‖u‖ = 1 := NormedSpace.norm_normalize nz
  have vanish : ⟪a,H p q x u w⟫ = 0 := by
    simp only [u,NormedSpace.normalize,map_smul,_root_.smul_apply,
      real_inner_smul_right,zero,mul_zero]
  have angle := cost hx va unit vw da dw
  rw [vanish,zero_sub,abs_neg] at angle
  have pay := cost hy va unit unit da
    (show ‖u-u‖ ≤ M.α by simpa using M.aperture.le)
  have pos : 0 < ⟪a,H p q y u u⟫ := by
    linarith only [(abs_le.mp pay).1,M.pos,M.form u unit angle]
  have n := norm_pos_iff.mpr nz
  rw [show v = ‖v‖ • u from (NormedSpace.norm_smul_normalize v).symm]
  simp only [map_smul,_root_.smul_apply,real_inner_smul_right]
  exact mul_pos n (mul_pos n pos)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeControl
