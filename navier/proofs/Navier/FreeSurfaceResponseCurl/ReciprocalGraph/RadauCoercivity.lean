import Navier.FreeSurfaceResponse.Temporal

/-! Radau IIA two-stage energy-norm validation. The residual here is for
the scaled stages A⁻¹ e + D L e = r, expressed by its energy Riesz vector. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radau_inverse_weighted (x y : E) :
    (3 / 4 : ℝ) * inner ℝ x ((3 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) +
        (1 / 4 : ℝ) * inner ℝ y ((-9 / 2 : ℝ) • x + (5 / 2 : ℝ) • y) =
      (3 / 4 : ℝ) * ‖x‖ ^ 2 + (1 / 4 : ℝ) * ‖y‖ ^ 2 + (3 / 8 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
  ring

private theorem twoInner_le_squares (x r : E) :
    2 * inner ℝ x r ≤ ‖x‖ ^ 2 + ‖r‖ ^ 2 := by
  have nonnegative := sq_nonneg ‖x - r‖
  rw [norm_sub_sq_real] at nonnegative
  linarith only [nonnegative]

/-- The passive within-stage operator may include the same duration in both
stages. The residual uses the Riesz representation in the energy metric. -/
theorem radau_passive_stage_bound (x y d₀ d₁ r₀ r₁ : E)
    (first : (3 / 2 : ℝ) • x + (1 / 2 : ℝ) • y + d₀ = r₀)
    (last : (-9 / 2 : ℝ) • x + (5 / 2 : ℝ) • y + d₁ = r₁)
    (firstPassive : 0 ≤ inner ℝ x d₀) (lastPassive : 0 ≤ inner ℝ y d₁) :
    (3 / 4 : ℝ) * ‖x‖ ^ 2 + (1 / 4 : ℝ) * ‖y‖ ^ 2 + (3 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤
      (3 / 4 : ℝ) * ‖r₀‖ ^ 2 + (1 / 4 : ℝ) * ‖r₁‖ ^ 2 := by
  have e₀ := congrArg (inner ℝ x) first
  have e₁ := congrArg (inner ℝ y) last
  have pairing := radau_inverse_weighted x y
  simp only [inner_add_right] at e₀ e₁ pairing
  linarith only [pairing, e₀, e₁, firstPassive, lastPassive,
    twoInner_le_squares x r₀, twoInner_le_squares y r₁]

theorem radau_passive_endpoint_bound (x y d₀ d₁ r₀ r₁ : E)
    (first : (3 / 2 : ℝ) • x + (1 / 2 : ℝ) • y + d₀ = r₀)
    (last : (-9 / 2 : ℝ) • x + (5 / 2 : ℝ) • y + d₁ = r₁)
    (firstPassive : 0 ≤ inner ℝ x d₀) (lastPassive : 0 ≤ inner ℝ y d₁) :
    ‖y‖ ^ 2 ≤ 4 * ((3 / 4 : ℝ) * ‖r₀‖ ^ 2 + (1 / 4 : ℝ) * ‖r₁‖ ^ 2) := by
  have stage := radau_passive_stage_bound x y d₀ d₁ r₀ r₁ first last firstPassive lastPassive
  linarith only [stage, sq_nonneg ‖x‖, sq_nonneg ‖x - y‖]

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
