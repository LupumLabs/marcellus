import Max.Hypotheses.Electrostatics.MirrorSupport

/-! # A sign-compatible affine distance profile with no Euclidean lift -/

namespace Max.Hypotheses.Electrostatics.MirrorLift

open MirrorArc

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

def witness := sites Example.x Example.y Example.z

/-- at weight ratio 1/64. The distance ratios are 1, 4 and
the positive cube root of 128/65, repeated across the mirror. -/
def profile (r : ℝ) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![1, 4, r] ![1, 4, r]

private theorem no_lift (r : ℝ) (hr : r ^ 2 < 4) (p : Point) (μ : ℝ) (hμ : 0 < μ)
    (h : ∀ i, dist p (witness i) ^ 2 = μ * profile r i ^ 2) : False := by
  have a := h (.inl 0)
  have b := h (.inl 1)
  have c := h (.inl 2)
  have d := h (.inr 0)
  norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs,
    witness, Example.x, Example.y, Example.z, sites, profile] at a b c d
  have z : p 2 = 0 := by linarith
  rw [z] at a b c
  -- The horizontal displacement alone already costs too much squared distance.
  have x : 8 * p 0 = 15 * μ := by linarith
  linarith [mul_lt_mul_of_pos_left hr hμ, sq_nonneg (p 0 - 3), sq_nonneg (p 1)]

/-- Positive distances, both cancellations and the linearized metric equations
all hold. No positive rescaling gives actual squared distances. -/
theorem false_positive :
    ∃ d : Fin 3 ⊕ Fin 3 → ℝ, (∀ i, 0 < d i) ∧
      Relation witness (fun i => signs i / d i ^ 3) ∧
      (∃ (x : Point) (s μ : ℝ), 0 < s ∧ 0 < μ ∧
        ∀ i, μ * d i ^ 2 = ‖witness i‖ ^ 2 - 2 * inner ℝ x (witness i) + s) ∧
      ¬ ∃ (p : Point) (μ : ℝ), 0 < μ ∧ ∀ i, dist p (witness i) ^ 2 = μ * d i ^ 2 := by
  obtain ⟨r, hr, cube⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    (continuous_id.pow 3).continuousOn (show (128 / 65 : ℝ) ∈ Set.Ioo (1 ^ 3) (2 ^ 3) by norm_num)
  change r ^ 3 = 128 / 65 at cube
  have pos : 0 < r := lt_trans zero_lt_one hr.1
  refine ⟨profile r, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (i|i) <;> fin_cases i <;> norm_num [profile] <;> exact pos
  · norm_num [Fintype.sum_sum_type, Fin.sum_univ_three, profile, signs, cube]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    ext i
    fin_cases i <;> norm_num [witness, Example.x, Example.y, Example.z, sites, signs, profile, cube]
  · refine ⟨!₂[30, (4 * r ^ 2 - 19) / 2, 0], 89 + 8 * r ^ 2, 16,
      by positivity, by norm_num, ?_⟩
    rintro (i|i) <;> fin_cases i <;>
      norm_num [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three,
        witness, Example.x, Example.y, Example.z, sites, profile] <;> ring
  · rintro ⟨p, μ, hμ, h⟩
    exact no_lift r (by nlinarith [hr.2]) p μ hμ h

end
end Max.Hypotheses.Electrostatics.MirrorLift
