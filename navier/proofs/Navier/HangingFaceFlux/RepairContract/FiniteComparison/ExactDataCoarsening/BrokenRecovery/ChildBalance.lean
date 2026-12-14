import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Route integrated divergence balances inside the four-child unit parent. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening
namespace BrokenRecovery

/-- Cells follow the cycle southwest, southeast, northeast, northwest.
Normal `i` points from cell `i` to the next cell. Every shared edge has length `1/2`. -/
noncomputable def netInternalOutflow (normal : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(normal 0 - normal 3) / 2, (normal 1 - normal 0) / 2,
    (normal 2 - normal 1) / 2, (normal 3 - normal 2) / 2]

/-- Each required amount is the cell's integrated divergence minus its prescribed
outer flux. The spanning path leaves the closing edge at zero. -/
def routeInternalNormals (required : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * required 0, 2 * (required 0 + required 1),
    2 * (required 0 + required 1 + required 2), 0]

theorem routed_normals_balance {required : Fin 4 → ℝ} (gauss : ∑ i, required i = 0) :
    netInternalOutflow (routeInternalNormals required) = required := by
  rw [Fin.sum_univ_four] at gauss
  funext i
  fin_cases i <;> simp [netInternalOutflow, routeInternalNormals] <;> linarith

/-- Global Gauss compatibility is sufficient for the integrated child rows.
Each child's polynomial lift still carries its complete prescribed normals. -/
theorem exists_internal_normals_iff (required : Fin 4 → ℝ) :
    (∃ normal, normal 3 = 0 ∧ netInternalOutflow normal = required) ↔
      ∑ i, required i = 0 := by
  constructor
  · rintro ⟨normal, _, rfl⟩
    simp [netInternalOutflow, Fin.sum_univ_four]
    ring
  · intro gauss
    exact ⟨routeInternalNormals required, by simp [routeInternalNormals],
      routed_normals_balance gauss⟩

end BrokenRecovery
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening
