import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Primitive
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Sharp

/-! Exact sign, degree-budget and cancellation controls on the actual local traces. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair

open Polynomial PhysicalRTk
noncomputable section

private theorem eval_mode_one (t : ℝ) : (mode 1).eval t = 1 - 2 * t := by
  norm_num [mode, legendre, shiftedLegendre, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_mode_two (t : ℝ) : (mode 2).eval t = 1 - 6 * t + 6 * t^2 := by
  norm_num [mode, legendre, shiftedLegendre, Finset.sum_range_succ, Nat.choose]
  ring

/-- The sign convention makes the lower half positive and the upper half negative. -/
theorem degree_one_defect : defect 1 1 = (C (1/2), C (-1/2)) := by
  apply Prod.ext <;> apply Polynomial.funext <;> intro x
  · change (1 • (lowerHalf (mode 1) - scale 1 • mode 1) : ℝ[X]).eval x = _
    simp [lowerHalf, scale, eval_smul, eval_mode_one]
    ring
  · change (1 • (upperHalf (mode 1) - scale 1 • mode 1) : ℝ[X]).eval x = _
    simp [upperHalf, scale, eval_smul, eval_mode_one]
    ring

/-- Two independently zero-ended primitives would erase this actual hanging midpoint value. -/
theorem degree_one_primitive_midpoint : (primitiveHalves 1 1).1.eval 1 = 1/4 ∧
    (primitiveHalves 1 1).2.eval 0 = 1/4 := by
  obtain ⟨_, hl, hu, _⟩ := primitiveHalves_endpoints (n := 1) (by decide) 1
  rw [hl, hu]
  norm_num [primitive, EndpointRecovery.primitiveMode, EndpointRecovery.previous, legendre,
    shiftedLegendre, Finset.sum_range_succ, Nat.choose, smul_eq_C_mul]

/-- Both degree budgets and the relaxed half-mass value differ already at `n = 1, α = 1`. -/
theorem degree_one_costs :
    repairCost 1 1 0 = 1/4 ∧ repairCost 1 1 (optimalChange 1 1) = 5/32 ∧
      finePair (defect 1 1) (defect 1 1) / 2 = 1/8 := by
  have ht : optimalChange 1 1 ∈ degreeLE ℝ 1 := (degreeLE ℝ 1).smul_mem _ (mode_degreeLE 1)
  have h := (full_degree_attained_iff 1 1 ht).mpr rfl
  rw [lower_degree_cost 1 1 (degreeLT ℝ 1).zero_mem, h, defect_mass]
  norm_num [scale, topMass]

/-- At degree two the two mismatches have opposite, nonconstant, zero-mean profiles. -/
theorem degree_two_defect : defect 2 1 = ((3/4 : ℝ) • mode 1, (-3/4 : ℝ) • mode 1) := by
  apply Prod.ext <;> apply Polynomial.funext <;> intro x
  · change (1 • (lowerHalf (mode 2) - scale 2 • mode 2) : ℝ[X]).eval x = ((_ : ℝ) • mode 1).eval x
    simp [lowerHalf, scale, eval_smul, eval_mode_one, eval_mode_two]
    ring
  · change (1 • (upperHalf (mode 2) - scale 2 • mode 2) : ℝ[X]).eval x = ((_ : ℝ) • mode 1).eval x
    simp [upperHalf, scale, eval_smul, eval_mode_one, eval_mode_two]
    ring

/-- Even separate mean checks on both halves accept the degree-two defect although its
positive physical mass is `3/16`. -/
theorem separate_means_miss_degree_two : coarsePair (defect 2 1).1 1 = 0 ∧
    coarsePair (defect 2 1).2 1 = 0 ∧ finePair (defect 2 1) (defect 2 1) = 3/16 := by
  have ho := mode_orthogonal 1 (q := 1) (mem_degreeLT.mpr (by norm_num))
  rw [defect_mass, degree_two_defect]
  norm_num [map_smul, ho, scale, topMass]

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
