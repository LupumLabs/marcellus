import Max.Hypotheses.PolyMax.Energy.Cleared.Homogeneous

/-! # The matrix of one field derivative after multiplication by distance to the sixth -/

namespace Max.Hypotheses.PolyMax.Energy

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def matrix (y : Space) : Space →L[ℝ] Space :=
  ‖y‖ ^ 3 • ContinuousLinearMap.id ℝ Space -
    (3 * ‖y‖) • (innerSL ℝ y).smulRight y

theorem matrix_apply (y v : Space) :
    matrix y v = ‖y‖ ^ 3 • v - (3 * ‖y‖ * ⟪y, v⟫) • y := by
  simp [matrix, smul_smul]

theorem matrix_self (y : Space) : matrix y y = (-2 * ‖y‖ ^ 3) • y := by
  rw [matrix_apply, real_inner_self_eq_norm_sq, ← sub_smul]
  congr 1
  ring

theorem matrix_zero : matrix 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  simp [matrix_apply]

private theorem matrix_hom (t : ℝ) (ht : 0 < t) (y : Space) :
    matrix (t • y) = t ^ 3 • matrix y := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply, matrix_apply, matrix_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, real_inner_smul_left, smul_sub, smul_smul, smul_smul, smul_smul]
  congr 2 <;> ring

private theorem matrix_off (y : Space) (hy : y ≠ 0) : ContDiffAt ℝ 2 matrix y :=
  ((contDiffAt_norm ℝ hy).pow 3).smul contDiffAt_const |>.sub
    ((contDiffAt_const.mul (contDiffAt_norm ℝ hy)).smul
      ((innerSL ℝ (E := Space)).contDiff.contDiffAt.smulRight contDiffAt_id))

theorem contDiff_matrix : ContDiff ℝ 2 matrix :=
  contDiff_homogeneous (n := 2) matrix_zero matrix_hom matrix_off

theorem matrix_deriv_zero :
    HasFDerivAt matrix (0 : Space →L[ℝ] Space →L[ℝ] Space) 0 :=
  homogeneous_deriv_zero matrix_zero matrix_hom
    (fun y hy => (matrix_off y hy).continuousAt) (by decide)

end
end Max.Hypotheses.PolyMax.Energy
