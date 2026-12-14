import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Navier.FrozenTraceReplay.FrozenTrace
import Navier.FrozenTraceReplay.Summary

/-! Exact controls for falsified charges, known forcing, and dense late replay. -/

namespace Navier.FrozenTraceReplay

open FrozenTrace Matrix

set_option autoImplicit false
set_option warningAsError true

private def coordinate (offset : ℚ) : AffineRow ℚ (Fin 1) := ⟨fun _ => 1, offset⟩

private def translatedStage (forcing offset : ℚ) : Stage ℚ (Fin 1) :=
  ⟨1, fun _ => forcing, coordinate offset, Substochastic.one⟩

/-- A change from the zero observation to a coordinate costs one even on the identity stage. -/
theorem zero_to_coordinate_charge :
    totalCharge (chargedEdges (Prefix.initial (Equiv.refl (Fin 1)) (⟨0, 0⟩ : AffineRow ℚ (Fin 1)))
      [translatedStage 0 0]) = 1 := by
  rw [totalCharge_chargedEdges]
  norm_num [localCharges, translatedStage, Stage.localCharge, Stage.localIncrement,
    coordinate, Matrix.vecMul_one, Pi.sub_apply]

/-- The counterexample is rejected by the half-budget admission check. -/
theorem zero_to_coordinate_rejects_half_budget :
    ¬ totalCharge (chargedEdges (Prefix.initial (Equiv.refl (Fin 1)) (⟨0, 0⟩ : AffineRow ℚ (Fin 1)))
      [translatedStage 0 0]) ≤ 1 / 2 := by
  rw [zero_to_coordinate_charge]
  norm_num

/-- When the coefficient is stationary, the zero charge still permits an exact changing offset. -/
theorem forced_coordinate_keeps_exact_offset (input : Fin 1 → ℚ) :
    let initial := coordinate (-4)
    let current := (Prefix.initial (Equiv.refl (Fin 1)) initial).after [translatedStage 3 0]
    let stage := translatedStage 2 7
    totalCharge (chargedEdges current [stage]) = 0 ∧
      (current.advance stage).affineRow.offset = 12 ∧
      (current.advance stage).affineRow.eval input = input 0 + 12 := by
  dsimp only
  rw [totalCharge_chargedEdges, Prefix.affineRow_eval]
  norm_num [Prefix.after, Prefix.apply,
    Stage.apply, localCharges, Stage.localCharge, Stage.localIncrement, translatedStage,
    coordinate, Matrix.one_mulVec, Matrix.vecMul_one, AffineRow.eval, dotProduct, Pi.add_apply]
  ring_nf

private def firstCoordinate : AffineRow ℚ (Fin 2) :=
  ⟨fun i => if i = 0 then 1 else 0, 0⟩

private def denseStage : Stage ℚ (Fin 2) where
  matrix := fun i j => if i = j then 3 / 8 else 1 / 8
  forcing := fun _ => 1 / 8
  observation := firstCoordinate
  substochastic := by
    constructor
    · intro i j
      change 0 ≤ (if i = j then (3 / 8 : ℚ) else 1 / 8)
      split <;> norm_num
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_two]

private def denseStages : List (Stage ℚ (Fin 2)) := List.replicate 32 denseStage

/-- Each charge is `3/4`, so tolerance `1/4` selects the anchor after all 32 stages.
The linear measurement halves each step and the forcing tends to `1/4`. -/
private def denseLastAnchor : Option (ℕ × ℚ × ℚ) :=
  let start := Prefix.initial (Equiv.refl (Fin 2)) firstCoordinate
  let first := start.affineRow
  let edges := chargedEdges start denseStages
  let tolerance : ℚ := 1 / 4
  let selected := selectedAnchors tolerance first edges
  if h : 32 < selected.length then
    let index : Fin selected.length := ⟨32, h⟩
    let entry := selected.get index
    let basis := anchorBasis tolerance first edges
    let measurements := anchorMeasurements basis (fun _ => 1)
    some (entry.traceIndex, measurements.get index, entry.trace.offset)
  else none

#guard denseLastAnchor == some
  (32, (1 / 2 : ℚ) ^ (32 : ℕ), (1 - (1 / 2 : ℚ) ^ (32 : ℕ)) / 4)

private def denseFinalState : ℚ × ℚ :=
  let final := replay (Equiv.refl (Fin 2)) (fun _ => 1) denseStages
  (final 0, final 1)

#guard
  let scale := (1 / 2 : ℚ) ^ (32 : ℕ)
  let expected := scale + (1 - scale) / 4
  denseFinalState == (expected, expected)

end Navier.FrozenTraceReplay
