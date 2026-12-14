import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Max.Whitney.ProjectedResidual

/-! Exact two-coordinate controls for projected mixed-action residuals. -/

namespace Max.ProjectedResidualRegressions

open Matrix Max.MixedPairing Max.ProjectedResidual

set_option autoImplicit false

private def gradient : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

private def row (a b : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![a, b]

private theorem gradient_idempotent : gradient * gradient = gradient := by
  ext i e
  fin_cases i <;> fin_cases e <;> norm_num [gradient, Matrix.mul_apply, Fin.sum_univ_two]

private theorem gradient_adjoint : gradientᵀ * 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) * gradient := by
  rw [Matrix.mul_one, Matrix.one_mul]
  ext i e
  fin_cases i <;> fin_cases e <;> rfl

private theorem row_action (a b : ℝ) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (row a b) i e = i 0 * (a * e 0 + b * e 1) := by
  simp [row, mixed, mulVec, dotProduct, Fin.sum_univ_two]

private theorem one_energy (i : Fin 1 → ℝ) :
    energy (1 : Matrix (Fin 1) (Fin 1) ℝ) i = (i 0) ^ 2 := by
  simp [mixed, dotProduct, pow_two]

private theorem two_energy (e : Fin 2 → ℝ) :
    energy (1 : Matrix (Fin 2) (Fin 2) ℝ) e = (e 0) ^ 2 + (e 1) ^ 2 := by
  simp [mixed, dotProduct, Fin.sum_univ_two, pow_two]

private theorem gradient_vector (e : Fin 2 → ℝ) : gradient *ᵥ e = ![e 0, 0] := by
  funext k
  fin_cases k <;> norm_num [gradient, mulVec, dotProduct, Fin.sum_univ_two]

private theorem complement_vector (e : Fin 2 → ℝ) : (1 - gradient) *ᵥ e = ![0, e 1] := by
  rw [sub_mulVec, one_mulVec, gradient_vector]
  funext k
  fin_cases k <;> simp

private theorem gradient_bound (a b : ℝ) :
    ComponentBound (row a b) 1 1 gradient (a ^ 2) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  simp [gradient_vector, row_action, one_energy, two_energy]
  ring_nf
  exact le_rfl

private theorem complement_bound (a b : ℝ) :
    ComponentBound (row a b) 1 1 (1 - gradient) (b ^ 2) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  simp [complement_vector, row_action, one_energy, two_energy]
  ring_nf
  exact le_rfl

/-- Even with zero mask and two compatible forms, a rank-one complementary
repair can exceed any proposed finite squared bound. -/
theorem empty_mask_repair_unbounded (boundSq : ℝ) :
    ∃ (stored reference mask repair : Matrix (Fin 1) (Fin 2) ℝ)
      (projector : Matrix (Fin 2) (Fin 2) ℝ),
        projector * projector = projector ∧ projectorᵀ = projector ∧
        mask = 0 ∧ stored - reference = mask + repair ∧
        stored * projector = 0 ∧ reference * projector = 0 ∧
        ¬ UniformBound (stored - reference) 1 1 boundSq := by
  let stored := row 0 (|boundSq| + 1)
  refine ⟨stored, 0, 0, stored, gradient, gradient_idempotent, ?_, rfl, by simp, ?_, by simp, ?_⟩
  · simpa only [Matrix.mul_one, Matrix.one_mul] using gradient_adjoint
  · ext i e
    fin_cases i
    fin_cases e <;>
      norm_num [stored, row, gradient, Matrix.mul_apply, Fin.sum_univ_two]
  · intro accepted
    have test := accepted ![1] ![0, 1]
    norm_num [stored, row_action, one_energy, two_energy] at test
    nlinarith only [test, le_abs_self boundSq, abs_nonneg boundSq, sq_nonneg |boundSq|]

/-- The mask and repair each contribute two on the complement, while the
gradient leakage is three. The input `[3, 4]` attains the squared bound 25. -/
theorem orthogonal_blocks_attain_rss :
    UniformBound (row 3 4) 1 1 25 ∧
      ∀ boundSq : ℝ, boundSq < 25 → ¬ UniformBound (row 3 4) 1 1 boundSq := by
  have complete : row 3 4 - 0 = row 17 2 + row (-14) 2 := by
    ext i e
    fin_cases i
    fin_cases e <;> norm_num [row]
  have leakage : ComponentBound (row 3 4 - 0) 1 1 gradient (3 ^ 2) := by
    simpa only [sub_zero] using gradient_bound 3 4
  have checked := projected_residual_bound (row 3 4) 0 (row 17 2) (row (-14) 2)
    1 1 gradient 2 2 3
    (fun i => by rw [one_energy]; exact sq_nonneg _) (fun e => by rw [two_energy]; positivity)
    gradient_idempotent gradient_adjoint complete (by norm_num) (by norm_num) (by norm_num)
    (complement_bound 17 2) (complement_bound (-14) 2) leakage
  refine ⟨by norm_num at checked; exact checked, ?_⟩
  intro boundSq tooSmall accepted
  have test := accepted ![1] ![3, 4]
  norm_num [row_action, one_energy, two_energy] at test
  linarith only [test, tooSmall]

end Max.ProjectedResidualRegressions

/-- info: 'Max.ProjectedResidualRegressions.empty_mask_repair_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedResidualRegressions.empty_mask_repair_unbounded

/-- info: 'Max.ProjectedResidualRegressions.orthogonal_blocks_attain_rss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedResidualRegressions.orthogonal_blocks_attain_rss
