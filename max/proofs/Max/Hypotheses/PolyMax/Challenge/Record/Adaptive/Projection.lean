import Max.Hypotheses.PolyMax.Basic

/-! # An angle-independent lower bound for opposite Coulomb terms

For any two unit axes, the difference of the two weighted derivatives
gains at least the absolute difference of their masses. In dimension
three this is exact on the common perpendicular.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def projectOn (u w : E) := ⟪u,w⟫ • u
def radialAction (u w : E) := w - (3:ℝ) • projectOn u w

variable {u v : E} {a b : ℝ}

theorem radialAction_le (hu : ‖u‖ = 1) (w : E) : ‖radialAction u w‖ ≤ 2 * ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have le := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u w) 2
  rw [sq_abs,hu,one_mul] at le
  rw [radialAction, projectOn,smul_smul,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm u w,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
  linarith

/-- Exact sum of squares behind the two-site gain estimate. -/
theorem projector_identity (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) (w : E) :
    ‖a • radialAction u w - b • radialAction v w‖^2 =
      (a-b)^2 * ‖w‖^2 + 3 * ‖a • projectOn u w - b • projectOn v w‖^2 +
      6*a*b * ‖projectOn u w - projectOn v w‖^2 := by
  have eq : a • radialAction u w - b • radialAction v w =
      (a-b) • w - (3:ℝ) • (a • projectOn u w - b • projectOn v w) := by
    unfold radialAction
    module
  rw [eq,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,norm_sub_sq_real,norm_sub_sq_real]
  simp only [projectOn, real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    hu,hv,mul_one,mul_pow,sq_abs]
  rw [real_inner_comm u w,real_inner_comm v w]
  ring

theorem opposite_gain (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (w : E) :
    |a-b| * ‖w‖ ≤ ‖a • radialAction u w - b • radialAction v w‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,sq_abs,projector_identity hu hv]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end
end Max.Hypotheses.PolyMax.Challenge.Record
