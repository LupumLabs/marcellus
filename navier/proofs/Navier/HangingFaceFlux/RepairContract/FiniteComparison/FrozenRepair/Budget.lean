import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.TraceCertificate

/-! Relative budgets and the cost of inheriting an approximate old anchor. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A gap upper bound and a frozen error lower bound certify a relative budget.
The checked inequality uses multiplication and covers zero fresh error. -/
theorem relative_budget (fresh frozen : Submodule ℝ E)
    [fresh.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]
    (nested : frozen ≤ fresh) {a s q : E} (inherited : s - a ∈ fresh)
    {upper lower factor : ℝ} (factor_ge_one : 1 ≤ factor)
    (gapBound : ‖affineMinimizer fresh a q - affineMinimizer frozen s q‖ ^ 2 ≤ upper)
    (errorBound : lower ≤ minimumError frozen s q ^ 2)
    (budget : factor ^ 2 * upper ≤ (factor ^ 2 - 1) * lower) :
    minimumError frozen s q ≤ factor * minimumError fresh a q := by
  have split := nested_projection_error_sq (q := q) nested inherited
  have factor_nonneg : 0 ≤ factor := zero_le_one.trans factor_ge_one
  have coefficient : 0 ≤ factor ^ 2 - 1 := by
    have unit := (sq_le_sq₀ zero_le_one factor_nonneg).2 factor_ge_one
    linarith only [unit]
  have scaled := (mul_le_mul_of_nonneg_left gapBound (sq_nonneg factor)).trans
    (budget.trans (mul_le_mul_of_nonneg_left errorBound coefficient))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg factor_nonneg (norm_nonneg _))).1
  calc
    minimumError frozen s q ^ 2 =
        factor ^ 2 * minimumError frozen s q ^ 2 -
          (factor ^ 2 - 1) * minimumError frozen s q ^ 2 := by ring
    _ ≤ factor ^ 2 * minimumError frozen s q ^ 2 -
          factor ^ 2 * ‖affineMinimizer fresh a q - affineMinimizer frozen s q‖ ^ 2 :=
      sub_le_sub_left scaled _
    _ = (factor * minimumError fresh a q) ^ 2 := by rw [split]; ring

/-- Moving the inherited field changes the optimum only by the component fixed
by the frozen affine constraint. -/
theorem frozen_anchor_shift (frozen : Submodule ℝ E) [frozen.HasOrthogonalProjection]
    (s t q : E) :
    affineMinimizer frozen s q - affineMinimizer frozen t q =
      frozenᗮ.starProjection (s - t) := by
  rw [Submodule.starProjection_orthogonal_val]
  simp only [affineMinimizer]
  have projects := (frozen.starProjection.map_sub (q - s) (q - t)).symm
  rw [show (q - s) - (q - t) = -(s - t) by abel, map_neg] at projects
  rw [show s + frozen.starProjection (q - s) - (t + frozen.starProjection (q - t)) =
    (s - t) + (frozen.starProjection (q - s) - frozen.starProjection (q - t)) by abel]
  rw [projects, ← sub_eq_add_neg]

/-- A certified old algebraic allowance transfers an exact-anchor gap bound
to the gap at a supplied feasible old iterate. -/
theorem gap_le_of_approximate_anchor (frozen : Submodule ℝ E) [frozen.HasOrthogonalProjection]
    {s t q freshOptimum : E} {gap allowance : ℝ}
    (exactGap : ‖freshOptimum - affineMinimizer frozen t q‖ ≤ gap)
    (oldAllowance : ‖s - t‖ ≤ allowance) :
    ‖freshOptimum - affineMinimizer frozen s q‖ ≤ gap + allowance := by
  have shift : ‖affineMinimizer frozen s q - affineMinimizer frozen t q‖ ≤ allowance := by
    rw [frozen_anchor_shift]
    exact (frozenᗮ.norm_starProjection_apply_le (s - t)).trans oldAllowance
  have reverse : ‖affineMinimizer frozen t q - affineMinimizer frozen s q‖ ≤ allowance := by
    rw [norm_sub_rev]
    exact shift
  calc
    ‖freshOptimum - affineMinimizer frozen s q‖ ≤ ‖freshOptimum - affineMinimizer frozen t q‖ +
        ‖affineMinimizer frozen t q - affineMinimizer frozen s q‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ gap + allowance := add_le_add exactGap reverse

/-- A checked local trace solve and frozen objective lower bound suffice for acceptance. -/
theorem LocalTraceLifts.relative_budget_of_solve
    {P O : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup O] [InnerProductSpace ℝ O] {ι : Type*} [Fintype ι]
    {split : PhysicalSplit E P O} {old frozen fresh : Submodule ℝ E}
    [old.HasOrthogonalProjection] [frozen.HasOrthogonalProjection] [fresh.HasOrthogonalProjection]
    (L : LocalTraceLifts split old frozen fresh ι) {a q : E} {x : ι → ℝ}
    (solves : L.parentGram *ᵥ x = L.forcing a q) {lower factor : ℝ}
    (factor_ge_one : 1 ≤ factor)
    (errorBound : lower ≤ minimumError frozen (affineMinimizer old a q) q ^ 2)
    (budget : factor ^ 2 * (x ⬝ᵥ L.forcing a q) ≤ (factor ^ 2 - 1) * lower) :
    minimumError frozen (affineMinimizer old a q) q ≤ factor * minimumError fresh a q :=
  relative_budget fresh frozen L.frozen_le_fresh
    (L.old_le_fresh (affineMinimizer_feasible old a q)) factor_ge_one
    (L.gap_sq_le_of_local_trace_solve a q solves) errorBound budget

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair
