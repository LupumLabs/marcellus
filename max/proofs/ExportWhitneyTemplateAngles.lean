import Max.WhitneyTemplateAngleChecks
import Lean.Data.Json

/-! Export the matrices named in the checked angle statements. -/

open Lean Matrix
open Max.WhitneyTemplateAngleChecks
  (startingMass sourceGram diagonalTargetGram diagonalCrossGram diagonalSolve
    fanTargetGram fanCrossGram fanSolve starting_mass_lower diagonal_gram_solve fan_gram_solve
    diagonal_one_sixteenth fan_one_sixteenth)

set_option autoImplicit false

example : (startingMass - (1 / 6 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ)).PosSemidef :=
  starting_mass_lower

example : diagonalTargetGram * diagonalSolve = diagonalCrossGramᵀ := diagonal_gram_solve
example : fanTargetGram * fanSolve = fanCrossGramᵀ := fan_gram_solve

example : (sourceGram - diagonalCrossGram * diagonalSolve - (1 / 16 : ℚ) • sourceGram).PosSemidef :=
  diagonal_one_sixteenth

example : (sourceGram - fanCrossGram * fanSolve - (1 / 16 : ℚ) • sourceGram).PosSemidef :=
  fan_one_sixteenth

private def encodeMatrix {m n : Nat} (entries : Matrix (Fin m) (Fin n) ℚ) : Json :=
  .arr (Array.ofFn fun i : Fin m => .arr (Array.ofFn fun j : Fin n =>
    let r := entries i j
    .arr #[toJson r.num, toJson r.den]))

private def exportedStartingMass : Matrix (Fin 5) (Fin 5) ℚ :=
  Max.WhitneyTemplateAngleChecks.startingMass

private def angleTables : Json :=
  Json.mkObj [
    ("startingMass", encodeMatrix exportedStartingMass),
    ("sourceGram", encodeMatrix sourceGram),
    ("diagonalTargetGram", encodeMatrix diagonalTargetGram),
    ("diagonalCrossGram", encodeMatrix diagonalCrossGram),
    ("fanTargetGram", encodeMatrix fanTargetGram),
    ("fanCrossGram", encodeMatrix fanCrossGram)]

namespace NestedReferenceControl

private def startingMass : Matrix (Fin 5) (Fin 5) ℚ := 0

example : exportedStartingMass 0 0 ≠ startingMass 0 0 := by decide +kernel

end NestedReferenceControl

def main : IO Unit := IO.println angleTables.compress
