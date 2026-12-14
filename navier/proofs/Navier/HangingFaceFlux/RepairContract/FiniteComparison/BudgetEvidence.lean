import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Physical budget evidence for a feasible repair and an independently chosen weak test. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The completed-square lower witness for a target difference `ξ` and a test field. -/
def dualLower (ξ g : E) : ℝ := 2 * inner ℝ ξ g - ‖g‖ ^ 2

/-- A test orthogonal to the weak directions bounds the weak squared minimum.
The test may be a rounded trial. No dual normal equations are required. -/
theorem dualLower_le_minimumError_sq (weak : Submodule ℝ E) [weak.HasOrthogonalProjection]
    {a q g : E} (test : g ∈ weakᗮ) :
    dualLower (q - a) g ≤ minimumError weak a q ^ 2 := by
  let w := affineMinimizer weak a q
  have orthogonal : inner ℝ (w - a) g = 0 :=
    Submodule.inner_right_of_mem_orthogonal (affineMinimizer_feasible weak a q) test
  rw [dualLower, minimumError, ← sub_add_sub_cancel q w a, inner_add_left, orthogonal, add_zero]
  have split := norm_sub_sq_real (q - w) g
  linarith only [split, sq_nonneg ‖q - w - g‖]

/-- Checked physical rows evaluate the completed square for any supplied coefficient vector. -/
theorem dualLower_of_gram {ι : Type*} [Fintype ι] (ξ : E) (tests : ι → E)
    (S : Matrix ι ι ℝ) (f y : ι → ℝ)
    (stiffness : ∀ i j, S i j = inner ℝ (tests i) (tests j))
    (load : ∀ i, f i = inner ℝ ξ (tests i)) :
    dualLower ξ (synthesis tests y) = 2 * (f ⬝ᵥ y) - y ⬝ᵥ (S *ᵥ y) := by
  have pairing : inner ℝ ξ (synthesis tests y) = f ⬝ᵥ y := by
    simp only [synthesis, inner_sum, real_inner_smul_right, dotProduct, load, mul_comm]
  rw [dualLower, pairing, ← real_inner_self_eq_norm_sq,
    inner_synthesis tests tests y y S stiffness]

/-- A lower dual score and an upper mismatch prove a relative budget for this
specific admitted candidate. A negative score can be replaced by zero. -/
theorem relative_budget_of_dual (native weak : Submodule ℝ E) [weak.HasOrthogonalProjection]
    (nested : native ≤ weak) {a q g : E} (candidate : {t : E // t - a ∈ native})
    (test : g ∈ weakᗮ) {lower upper factor : ℝ} (factor_nonneg : 0 ≤ factor)
    (lower_bound : lower ≤ max 0 (dualLower (q - a) g))
    (upper_bound : ‖q - candidate.val‖ ^ 2 ≤ upper)
    (budget : upper ≤ factor ^ 2 * lower) :
    candidate.val - a ∈ weak ∧ ‖q - candidate.val‖ ≤ factor * minimumError weak a q := by
  refine ⟨nested candidate.property, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg factor_nonneg (norm_nonneg _))).mp
  rw [mul_pow]
  exact upper_bound.trans (budget.trans (mul_le_mul_of_nonneg_left
    (lower_bound.trans (max_le (sq_nonneg _) (dualLower_le_minimumError_sq weak test)))
    (sq_nonneg factor)))

/-- Bind the relative decision to the checked physical Gram and load rows for
the actual target and candidate. Every test must annihilate the weak directions. -/
theorem relative_budget_of_gram {ι : Type*} [Fintype ι]
    (native weak : Submodule ℝ E) [weak.HasOrthogonalProjection] (nested : native ≤ weak)
    {a q : E} (candidate : {t : E // t - a ∈ native})
    (tests : ι → E) (admitted : ∀ i, tests i ∈ weakᗮ)
    (S : Matrix ι ι ℝ) (f y : ι → ℝ)
    (stiffness : ∀ i j, S i j = inner ℝ (tests i) (tests j))
    (load : ∀ i, f i = inner ℝ (q - a) (tests i))
    {lower upper factor : ℝ} (factor_nonneg : 0 ≤ factor)
    (lower_bound : lower ≤ max 0 (2 * (f ⬝ᵥ y) - y ⬝ᵥ (S *ᵥ y)))
    (upper_bound : ‖q - candidate.val‖ ^ 2 ≤ upper)
    (budget : upper ≤ factor ^ 2 * lower) :
    candidate.val - a ∈ weak ∧ ‖q - candidate.val‖ ≤ factor * minimumError weak a q := by
  have test : synthesis tests y ∈ weakᗮ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (admitted i)
  apply relative_budget_of_dual native weak nested candidate test factor_nonneg ?_ upper_bound budget
  rwa [dualLower_of_gram (q - a) tests S f y stiffness load]

/-- To prove a candidate over budget, compare its actual mismatch from below
with a weak feasible trial from above. -/
theorem over_relative_budget_of_weak_trial (weak : Submodule ℝ E) [weak.HasOrthogonalProjection]
    {a q candidate trial : E} (feasible : trial - a ∈ weak)
    {lower upper factor : ℝ} (factor_nonneg : 0 ≤ factor)
    (lower_bound : lower ≤ ‖q - candidate‖ ^ 2) (upper_bound : ‖q - trial‖ ^ 2 ≤ upper)
    (over : factor ^ 2 * upper < lower) :
    factor * minimumError weak a q < ‖q - candidate‖ := by
  have weak_bound : minimumError weak a q ^ 2 ≤ upper :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (minimumError_le weak (q := q) feasible)).trans upper_bound
  apply (sq_lt_sq₀ (mul_nonneg factor_nonneg (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left weak_bound (sq_nonneg factor))
    (over.trans_le lower_bound)

/-- An enclosure for a represented target transfers bounds for the same affine
data. The lower distance loses at most the target deviation. -/
theorem budget_bounds_of_target_error (weak : Submodule ℝ E) [weak.HasOrthogonalProjection]
    {a q represented candidate : E} {ε lower upper : ℝ}
    (deviation : ‖q - represented‖ ≤ ε) (lower_bound : lower ≤ minimumError weak a represented)
    (upper_bound : ‖represented - candidate‖ ≤ upper) :
    ‖q - candidate‖ ≤ upper + ε ∧ max 0 (lower - ε) ≤ minimumError weak a q := by
  have upper_transfer := (norm_sub_le_norm_sub_add_norm_sub q represented candidate).trans
    (add_le_add deviation upper_bound)
  have reversed : ‖represented - q‖ ≤ ε := by rwa [norm_sub_rev]
  have lower_transfer :=
    (abs_le.mp ((minimumError_lipschitz weak a represented q).trans reversed)).2
  refine ⟨by simpa only [add_comm] using upper_transfer, max_le (norm_nonneg _) ?_⟩
  linarith only [lower_bound, lower_transfer]

namespace BudgetControls

/-- A nontrivial test span can miss a unit weak residual in an orthogonal direction. -/
theorem incomplete_dual_tests_miss_unit_error :
    let axis : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
    let weak := ℝ ∙ axis 0
    let tests := ℝ ∙ axis 1
    tests ≤ weakᗮ ∧ tests ≠ ⊥ ∧
      (∀ g ∈ tests, dualLower (axis 2) g ≤ 0) ∧ minimumError weak 0 (axis 2) = 1 := by
  intro axis weak tests
  have inner_axis (i j : Fin 3) (h : i ≠ j) : inner ℝ (axis i) (axis j) = 0 := by
    simp [axis, EuclideanSpace.inner_single_left, h]
  have residual_weak : axis 2 ∈ weakᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact inner_axis _ _ (by decide)
  have residual_tests : axis 2 ∈ testsᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact inner_axis _ _ (by decide)
  have norm_one (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact inner_axis _ _ (by decide)
  · intro trivial
    have belongs : axis 1 ∈ tests := Submodule.mem_span_singleton_self _
    have zero := (Submodule.mem_bot ℝ).mp (trivial ▸ belongs)
    simpa only [zero, norm_zero, zero_ne_one] using norm_one 1
  · intro g hg
    rw [dualLower, Submodule.inner_left_of_mem_orthogonal hg residual_tests, mul_zero, zero_sub]
    exact neg_nonpos.mpr (sq_nonneg _)
  · have proj : weak.starProjection (axis 2) = 0 :=
      LinearMap.mem_ker.mp (weak.ker_starProjection ▸ residual_weak)
    simp only [minimumError, affineMinimizer, sub_zero, proj, zero_add, norm_one]

end BudgetControls

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison
