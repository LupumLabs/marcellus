import Max.Hypotheses.PolyMax.Basic

/-! # Testing a Coulomb derivative against a reflection

Reflect the test vector across the plane perpendicular to the cone axis.
For an aligned charge, this removes the mixed longitudinal and transverse
terms in the quadratic form. The remaining loss is bounded by three times
the squared sine of the angle to the axis, relative to the aligned quadratic form.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Cone

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def reflect (e v : Space) := v - (2 * ⟪e,v⟫) • e

theorem norm_reflect {e : Space} (unit : ‖e‖ = 1) (v : Space) : ‖reflect e v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [reflect, norm_sub_sq_real, real_inner_smul_right, real_inner_comm e v,
    norm_smul, Real.norm_eq_abs, unit, mul_one, sq_abs]
  ring

private theorem residual {e : Space} (unit : ‖e‖ = 1) (v : Space) :
    ‖v - ⟪e,v⟫ • e‖^2 = ‖v‖^2 - ⟪e,v⟫^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e v, norm_smul,
    Real.norm_eq_abs, unit, mul_one, sq_abs]
  ring

private theorem projection {e : Space} (unit : ‖e‖ = 1) (u v : Space) :
    (⟪u,v⟫ - ⟪e,u⟫*⟪e,v⟫)^2 ≤ (‖u‖^2 - ⟪e,u⟫^2) * (‖v‖^2 - ⟪e,v⟫^2) := by
  have h := abs_real_inner_le_norm (u - ⟪e,u⟫ • e) (v - ⟪e,v⟫ • e)
  have eq : ⟪u - ⟪e,u⟫ • e,v - ⟪e,v⟫ • e⟫ = ⟪u,v⟫ - ⟪e,u⟫*⟪e,v⟫ := by
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm e u,
      real_inner_self_eq_norm_sq, unit]
    ring
  rw [eq] at h
  have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow, residual unit, residual unit] at sq

/-- Angular factor for a single site after the reflection test. -/
def factor (e u v : Space) : ℝ := ⟪v,reflect e v⟫ - 3 * ⟪u,v⟫ * ⟪u,reflect e v⟫

theorem factor_bounds {e u : Space} (unit : ‖e‖ = 1) (hu : ‖u‖ = 1) (v : Space) :
    (3*⟪e,u⟫^2 - 2) * (‖v‖^2 + ⟪e,v⟫^2) ≤ factor e u v ∧
      factor e u v ≤ ‖v‖^2 + ⟪e,v⟫^2 := by
  have eq : factor e u v = ‖v‖^2 + (3*⟪e,u⟫^2 - 2) * ⟪e,v⟫^2 -
      3 * (⟪u,v⟫ - ⟪e,u⟫*⟪e,v⟫)^2 := by
    rw [factor, reflect, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm e v, real_inner_comm e u]
    ring
  have pr := projection unit u v
  rw [hu] at pr
  rw [eq]
  have a := sq_nonneg ⟪e,v⟫
  have b := sq_nonneg ‖u - ⟪e,u⟫ • e‖
  rw [residual unit,hu] at b
  constructor
  · linarith only [pr, mul_nonneg b a]
  · linarith [mul_nonneg b a, sq_nonneg (⟪u,v⟫ - ⟪e,u⟫*⟪e,v⟫)]

end
end Max.Hypotheses.PolyMax.Conditioned.Cone
