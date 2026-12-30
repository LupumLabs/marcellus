import Max.Hypotheses.PolyMax.Index.Physical
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # A quadratic half-turn for the dipole at infinity

The map `turn x` multiplies by the squared radius and rotates by a half-turn
about the radial line. For `A ≠ 0`, applying it to `x + A` gives an exterior
field with exactly one nonzero root, of positive determinant.
-/

namespace Max.Hypotheses.PolyMax.Index

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def turn (x : Space) : Space →L[ℝ] Space :=
  (2 : ℝ) • (innerSL ℝ x).smulRight x - ‖x‖ ^ 2 • ContinuousLinearMap.id ℝ Space

theorem turn_apply (x v : Space) :
    turn x v = (2 * ⟪x, v⟫) • x - ‖x‖ ^ 2 • v := by
  simp [turn, smul_smul]

theorem contDiff_turn : ContDiff ℝ 2 turn :=
  ((contDiff_const (c := (2 : ℝ))).smul
    ((innerSL ℝ (E := Space)).contDiff.smulRight contDiff_id)).sub
      ((contDiff_norm_sq ℝ).smul contDiff_const)

theorem turn_reflection (x v : Space) : turn x v = ‖x‖ ^ 2 • (ℝ ∙ x).reflection v := by
  by_cases hx : x = 0
  · simp [hx, turn_apply]
  rw [turn_apply, Submodule.reflection_singleton_apply, smul_sub, two_smul, smul_add,
    smul_smul, RCLike.ofReal_real_eq_id, id_eq,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), two_mul, add_smul]

theorem turn_det_pos {x : Space} (hx : x ≠ 0) : 0 < (turn x).det := by
  have eq : (turn x).toLinearMap = ‖x‖ ^ 2 • (ℝ ∙ x).reflection.toLinearMap :=
    LinearMap.ext (turn_reflection x)
  have dim := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx, show Module.finrank ℝ Space = 3 by simp [Space]] at dim
  change 0 < LinearMap.det (turn x).toLinearMap
  rw [eq, LinearMap.det_smul, Submodule.det_reflection,
    show Module.finrank ℝ (ℝ ∙ x)ᗮ = 2 by omega]
  exact mul_pos (pow_pos (pow_pos (norm_pos_iff.mpr hx) _) _) (by norm_num)

theorem turn_inner (x v w : Space) :
    ⟪turn x v, turn x w⟫ = ‖x‖ ^ 2 * (‖x‖ ^ 2 * ⟪v, w⟫) := by
  rw [turn_reflection, turn_reflection, real_inner_smul_left, real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map]

theorem turn_radial (x v : Space) : ⟪x, turn x v⟫ = ‖x‖ ^ 2 * ⟪x, v⟫ := by
  rw [turn_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

def exterior (A x : Space) : Space := turn x (x + A)

theorem contDiff_exterior (A : Space) : ContDiff ℝ 2 (exterior A) :=
  contDiff_turn.clm_apply (contDiff_id.add contDiff_const)

theorem exterior_zero {x : Space} (hx : x ≠ 0) (A : Space) :
    exterior A x = 0 ↔ x = -A := by
  rw [exterior, turn_reflection, smul_eq_zero,
    or_iff_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), map_eq_zero_iff _ (by exact
      (ℝ ∙ x).reflection.injective), eq_neg_iff_add_eq_zero]

theorem exterior_deriv (A : Space) : fderiv ℝ (exterior A) (-A) = turn (-A) := by
  have h := (contDiff_turn.differentiable (by norm_num) (-A)).hasFDerivAt.clm_apply
    ((hasFDerivAt_id (𝕜 := ℝ) (-A)).add_const A)
  simpa only [id_eq, neg_add_cancel, map_zero, add_zero, ContinuousLinearMap.comp_id] using! h.fderiv

theorem inner_add_pos {x y : Space} (h : ‖y‖ < ‖x‖) :
    0 < ⟪x, x + y⟫ := by
  rw [inner_add_right, real_inner_self_eq_norm_sq, sq]
  have lb := (neg_le_abs ⟪x, y⟫).trans (abs_real_inner_le_norm x y)
  linarith [mul_lt_mul_of_pos_left h ((norm_nonneg _).trans_lt h)]

theorem exterior_outward {x A : Space} (h : ‖A‖ < ‖x‖) : 0 < ⟪x, exterior A x⟫ := by
  rw [exterior, turn_radial]
  exact mul_pos (sq_pos_of_pos ((norm_nonneg _).trans_lt h)) (inner_add_pos h)

theorem exterior_inward_test {x A : Space} (hx : x ≠ 0) (h : ‖x‖ < ‖A‖) :
    0 < ⟪turn x A, exterior A x⟫ := by
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [exterior, turn_inner, add_comm x A]
  exact mul_pos hn (mul_pos hn (inner_add_pos h))

end
end Max.Hypotheses.PolyMax.Index
