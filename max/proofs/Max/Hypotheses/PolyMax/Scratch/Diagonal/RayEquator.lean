import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquatorCubic

/-! # A pure dipole cannot supply an ordinary fold

For any displacement x away from the origin and any unit e, the
absolute cubic times the radius is at most 66 times the residual
of the Jacobian applied to e. In particular an exact null direction
annihilates the cubic, even when the moment itself is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquator

open RayEquatorMixed Resolution.BranchCuspKernel NormedSpace
open scoped RealInnerProductSpace Resolution.BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {x e : Space}

theorem unit (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (v : Space) :
    |⟪e,D x v e e⟫| ≤ 66 * ‖B x v e‖ := by
  have a := (abs_real_inner_le_norm x e).trans_eq (show ‖x‖*‖e‖ = 1 by rw [hx,he,mul_one])
  have k : ⟪x,e⟫^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr a
  have small : |3-15*⟪x,e⟫^2| ≤ 18 := by
    rw [abs_le]
    constructor <;> linarith only [k,sq_nonneg ⟪x,e⟫]
  have low : |6*⟪x,e⟫*(3+5*⟪x,e⟫^2)| ≤ 48 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
      abs_of_nonneg (by positivity : 0 ≤ 3+5*⟪x,e⟫^2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 6))
      (show 3+5*⟪x,e⟫^2 ≤ 8 by linarith) (by positivity) (by norm_num)).trans_eq (by norm_num)
  have g := abs_real_inner_le_norm x (B x v e)
  rw [hx,one_mul] at g
  rw [RayEquatorCubic.formula hx he]
  apply (abs_add_le ..).trans
  rw [abs_mul _ ⟪x,v⟫,abs_mul _ ⟪x,B x v e⟫]
  apply (add_le_add (mul_le_mul low (RayEquatorMixed.radial_bound hx he v)
    (abs_nonneg _) (by norm_num)) (mul_le_mul small g (abs_nonneg _) (by norm_num))).trans_eq
  ring

theorem physical (hx : x ≠ 0) (he : ‖e‖ = 1) (v : Space) :
    ‖x‖ * |⟪e,D x v e e⟫| ≤ 66 * ‖B x v e‖ := by
  have pos := norm_pos_iff.mpr hx
  have norm := norm_normalize hx
  have ne := norm_pos_iff.mp (show 0 < ‖normalize x‖ by rw [norm]; norm_num)
  have second := radial_deriv (radial_deriv radial)
  have a : ‖x‖^4 • B x = B (normalize x) := by
    simpa only [norm_smul_normalize] using second.law _ pos _ ne
  have b : ‖x‖^5 • D x = D (normalize x) := by
    simpa only [norm_smul_normalize] using (radial_deriv second).law _ pos _ ne
  have h := unit norm he v
  rw [← a,← b] at h
  simp only [_root_.smul_apply,real_inner_smul_right,abs_mul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x‖^5),
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖^4)] at h
  apply le_of_mul_le_mul_left _ (show 0 < ‖x‖^4 by positivity)
  linarith only [h]

theorem degenerate (hx : x ≠ 0) (he : ‖e‖ = 1) {v : Space} (kill : B x v e = 0) :
    ⟪e,D x v e e⟫ = 0 := by
  have h := physical hx he v
  rw [kill,norm_zero,mul_zero] at h
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h (norm_pos_iff.mpr hx))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquator
