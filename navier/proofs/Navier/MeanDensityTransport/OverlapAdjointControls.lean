import Mathlib.Tactic.FinCases
import Navier.MeanDensityTransport.OverlapAdjoint

/-! Exact finite tests for the exceptional overlap row and capacity weights. -/

namespace Navier.MeanDensityTransport.OverlapAdjointControls

open Matrix
open Navier.PairedSecant.PairedHistory (Mesh)
open Navier.MeanDensityTransport.OverlapAdjoint
open Navier.PairedSquareBudget.TransportedSquare (rowVariance)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem extend_width_eight (z : Interior 6 → ℝ) (i : Fin 9) :
    zeroExtend z i = if h : 0 < i.val ∧ i.val < 8 then z ⟨i.val - 1, by omega⟩ else 0 := by
  fin_cases i <;> rfl

private def firstRow : Interior 6 → ℝ := fun i => if i = 0 then 8 / 9 else 0

/-- At width eight, the first reverse endpoint deficit contributes half of the energy loss. -/
theorem reverse_endpoint_deficit_required :
    let z := rowDensity (capacity .uniform) firstRow
    energy (capacity .uniform) firstRow -
      energy (capacity .shifted) (firstRow ᵥ* reverse 6) = 4 / 9 ∧
    (∑ j, capacity .shifted j * rowVariance (forward 6) z j) = 2 / 9 := by
  dsimp only
  rw [reverse_energy]
  constructor
  · rw [edgeSquareSum, Fin.sum_univ_eight]
    norm_num [difference, extend_width_eight, rowDensity, capacity, firstRow,
      Fin.ext_iff, -Fin.val_eq_zero_iff]
  · rw [Fin.sum_univ_seven]
    have distinct : Mesh.shifted ≠ Mesh.uniform := by decide
    norm_num [forward_variance, difference, extend_width_eight, rowDensity, capacity, firstRow,
      Fin.ext_iff, -Fin.val_eq_zero_iff, distinct]

private def firstTwo : Interior 6 → ℝ := fun i => if i.val < 2 then 1 else 0

/-- The actual reverse overlap increases zero-endpoint variation when the row mass is used
without the capacity normalization. -/
theorem reverse_unweighted_variation_increases :
    variation firstTwo = 2 ∧ variation (firstTwo ᵥ* reverse 6) = 13 / 6 := by
  constructor
  · rw [variation, Fin.sum_univ_eight]
    norm_num [difference, extend_width_eight, firstTwo]
  · have image : firstTwo ᵥ* reverse 6 =
        fun i => if i = 0 then 13 / 12 else if i = 1 then 2 / 3 else 0 := by
      funext i
      change (∑ j : Fin 7, firstTwo j * reverse 6 j i) = _
      rw [Fin.sum_univ_seven]
      fin_cases i <;>
        norm_num [reverse_entry, reverseWeight, firstTwo, Fin.ext_iff, -Fin.val_eq_zero_iff]
    rw [image, variation, Fin.sum_univ_eight]
    norm_num [difference, extend_width_eight, Fin.ext_iff, -Fin.val_eq_zero_iff]

end
end Navier.MeanDensityTransport.OverlapAdjointControls
