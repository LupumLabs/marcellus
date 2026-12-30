import Max.Hypotheses.PolyMax.Regular

/-! # Covariance under changes of length and charge units -/

namespace Max.Hypotheses.PolyMax

open Electrostatics

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {x : Space} {a b : ℝ}

theorem field_dilate (p : ι → Space) (q : ι → ℝ) (x : Space) (ha : 0 < a) (b : ℝ) :
    field (a • p) (b • q) (a • x) = (b / a ^ 2) • field p q x := by
  rw [field, field, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight, Pi.smul_apply, smul_eq_mul, dist_smul₀, Real.norm_of_nonneg ha.le,
    ← smul_sub, smul_smul]
  congr 1
  rw [mul_pow, div_mul_eq_mul_div, ← mul_div_assoc]
  field_simp

theorem jacobian_dilate (p : ι → Space) (q : ι → ℝ) (x : Space) (ha : 0 < a) (b : ℝ) :
    jacobian (a • p) (b • q) (a • x) = (b / a ^ 3) • jacobian p q x := by
  ext v : 1
  rw [smul_apply, jacobian_apply, jacobian_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x = p i
  · simp [hi]
  have ne := dist_ne_zero.mpr hi
  rw [smul_sub (b / a ^ 3)]
  simp only [Pi.smul_apply, smul_eq_mul, dist_smul₀, Real.norm_of_nonneg ha.le,
    ← smul_sub, real_inner_smul_left, smul_smul]
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

theorem unscale_jacobian (p : ι → Space) (q : ι → ℝ) (x : Space) (ha : 0 < a) :
    a ^ 3 • jacobian (a • p) q (a • x) = jacobian p q x := by
  have eq := jacobian_dilate p q x ha 1
  rw [one_smul] at eq
  rw [eq, smul_smul, one_div, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]

theorem scaled_jacobian_continuousAt (p : ι → Space) (q : ι → ℝ) {u : Space}
    (hu : ‖u‖ = 1) :
    ContinuousAt (fun z : ℝ × Space => jacobian (z.1 • p) q z.2) (0,u) := by
  let B := ContinuousLinearMap.smulRightL ℝ Space Space
  let v (i : ι) (z : ℝ × Space) := z.2 - (z.1 • p) i
  let d (i : ι) (z : ℝ × Space) := dist z.2 ((z.1 • p) i)
  let term (i : ι) (z : ℝ × Space) := (q i / d i z ^ 3) • ContinuousLinearMap.id ℝ Space -
    (3 * q i / d i z ^ 5) • B (innerSL ℝ (v i z)) (v i z)
  apply tendsto_finsetSum (f := term) (a := fun i => term i (0,u))
  intro i _
  have site : ContinuousAt (fun z : ℝ × Space => (z.1 • p) i) (0,u) :=
    continuousAt_fst.smul continuousAt_const
  have dv : ContinuousAt (v i) (0,u) := continuousAt_snd.sub site
  have dd : ContinuousAt (d i) (0,u) := continuousAt_snd.dist site
  have dd0 : d i (0,u) = 1 := by simp [d,hu]
  have ct : ContinuousAt (fun z => B (innerSL ℝ (v i z)) (v i z)) (0,u) := by
    apply ContinuousAt.clm_apply _ dv
    exact B.continuous.continuousAt.comp
      ((innerSL ℝ).continuous.continuousAt.comp dv)
  exact (((continuousAt_const.div (dd.pow 3) (by simp [dd0])).smul continuousAt_const).sub
    ((continuousAt_const.div (dd.pow 5) (by simp [dd0])).smul ct)).tendsto

theorem regular_dilate (reg : Nondegenerate p q x) (ha : 0 < a) (hb : b ≠ 0) :
    Nondegenerate (a • p) (b • q) (a • x) := by
  have away (i : ι) : a • x ≠ (a • p) i := (smul_right_injective Space ha.ne').ne (reg.1.1 i)
  refine ⟨⟨away,by rw [field_dilate p q x ha, reg.1.2, smul_zero]⟩,?_⟩
  have J (v : Space) : fderiv ℝ (field (a • p) (b • q)) (a • x) v =
      (b / a ^ 3) • fderiv ℝ (field p q) x v := by
    rw [fderiv_field away, fderiv_field reg.1.1, jacobian_dilate p q x ha, smul_apply]
  have same : ⇑(fderiv ℝ (field (a • p) (b • q)) (a • x)) =
      (fun v : Space => (b / a ^ 3) • v) ∘ fderiv ℝ (field p q) x := funext J
  rw [same]
  exact (MulAction.bijective₀ (div_ne_zero hb (pow_ne_zero _ ha.ne'))).comp reg.2

end Max.Hypotheses.PolyMax
