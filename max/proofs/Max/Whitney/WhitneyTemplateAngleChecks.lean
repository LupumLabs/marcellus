import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Whitney local first-departure angle checks

This module checks literal rational Gram matrices for A → B and A → F.
`proofs/test-whitney-template-angles.py` reconstructs these inputs from the
oriented Whitney triangles. The local Whitney template archive records the original
template and its independent verification.
-/

namespace Max.WhitneyTemplateAngleChecks

open Matrix

set_option autoImplicit false

private theorem psd_of_diagonal_factor {m n : ℕ}
    (d : Fin m → ℚ) (factor : Matrix (Fin m) (Fin n) ℚ) (nonnegative : 0 ≤ d) :
    (factorᵀ * diagonal d * factor).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal nonnegative).conjTranspose_mul_mul_same factor

/-- The source Gram in the same active basis for both first departures from A. -/
def sourceGram : Matrix (Fin 2) (Fin 2) ℚ :=
  !![3 / 4, 1 / 4;
    1 / 4, 3 / 4]

def diagonalTargetGram : Matrix (Fin 2) (Fin 2) ℚ :=
  !![3, 2;
    2, 2]

def diagonalCrossGram : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 0;
    0, 0]

def diagonalSolve : Matrix (Fin 2) (Fin 2) ℚ := 0

def fanTargetGram : Matrix (Fin 5) (Fin 5) ℚ :=
  !![5404289 / 7350, 6410213 / 4900, 95784403 / 132300, 302597 / 18900, -1726481 / 1323;
    6410213 / 4900, 5707987 / 2450, 18943877 / 14700, 91621 / 3150, -1024586 / 441;
    95784403 / 132300, 18943877 / 14700, 47193479 / 66150, 910493 / 56700, -25509121 / 19845;
    302597 / 18900, 91621 / 3150, 910493 / 56700, 6043 / 4050, -16082 / 567;
    -1726481 / 1323, -1024586 / 441, -25509121 / 19845, -16082 / 567, 9201149 / 3969]

def fanCrossGram : Matrix (Fin 2) (Fin 5) ℚ :=
  !![-105583 / 7168, -47475 / 1792, -103819 / 7168, -95 / 256, 23125 / 896;
    11471 / 7168, 5235 / 1792, 14187 / 7168, -65 / 256, -3125 / 896]

def fanSolve : Matrix (Fin 5) (Fin 2) ℚ :=
  !![274042681431 / 20844176688352, -18918949938321 / 20844176688352;
    -500174587268639 / 833767067534080, -298634455325801 / 833767067534080;
    643895715279 / 83376706753408, 82802606596761 / 83376706753408;
    123007922627533 / 416883533767040, -126940575396353 / 416883533767040;
    -239617778397893 / 416883533767040, -135257764824587 / 416883533767040]

/-- Form the loss from the checked target Gram solution. -/
def activeLoss {n : ℕ}
    (cross : Matrix (Fin 2) (Fin n) ℚ) (solution : Matrix (Fin n) (Fin 2) ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  sourceGram - cross * solution

theorem diagonal_gram_solve : diagonalTargetGram * diagonalSolve = diagonalCrossGramᵀ := by
  simp only [diagonalTargetGram, diagonalSolve, diagonalCrossGram, ← Matrix.mulᵣ_eq]
  decide +kernel

theorem fan_gram_solve : fanTargetGram * fanSolve = fanCrossGramᵀ := by
  simp only [fanTargetGram, fanSolve, fanCrossGram, ← Matrix.mulᵣ_eq]
  decide +kernel

/-- For the other diagonal, the active cross Gram vanishes. -/
theorem diagonal_active_loss : activeLoss diagonalCrossGram diagonalSolve = sourceGram := by
  simp [activeLoss, diagonalSolve]

theorem fan_active_loss : activeLoss fanCrossGram fanSolve =
    !![9114483119060421 / 85377747715489792, 3107644740307291 / 85377747715489792;
      3107644740307291 / 85377747715489792, 6347864367573381 / 85377747715489792] := by
  simp only [activeLoss, sourceGram, fanCrossGram, fanSolve, ← Matrix.mulᵣ_eq]
  decide +kernel

theorem diagonal_one_sixteenth :
    (activeLoss diagonalCrossGram diagonalSolve - (1 / 16 : ℚ) • sourceGram).PosSemidef := by
  let factor : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1 / 3; 0, 1]
  let weights : Fin 2 → ℚ := ![45 / 64, 5 / 8]
  have factored :
      activeLoss diagonalCrossGram diagonalSolve - (1 / 16 : ℚ) • sourceGram =
        factorᵀ * diagonal weights * factor := by
    simp only [diagonal_active_loss, sourceGram, factor, weights, ← Matrix.mulᵣ_eq]
    decide +kernel
  rw [factored]
  apply psd_of_diagonal_factor
  intro i
  fin_cases i <;> norm_num [weights]

theorem fan_one_sixteenth :
    (activeLoss fanCrossGram fanSolve - (1 / 16 : ℚ) • sourceGram).PosSemidef := by
  let factor : Matrix (Fin 2) (Fin 2) ℚ := !![1, 591205810750921 / 1704133731632279; 0, 1]
  let weights : Fin 2 → ℚ := ![5112401194896837 / 85377747715489792, 8842259942006895 / 436258235297863424]
  have factored :
      activeLoss fanCrossGram fanSolve - (1 / 16 : ℚ) • sourceGram =
        factorᵀ * diagonal weights * factor := by
    simp only [fan_active_loss, sourceGram, factor, weights, ← Matrix.mulᵣ_eq]
    decide +kernel
  rw [factored]
  apply psd_of_diagonal_factor
  intro i
  fin_cases i <;> norm_num [weights]

/-- The second active coordinate disproves the larger threshold for A → F. -/
theorem fan_one_tenth_fails :
    ¬ (activeLoss fanCrossGram fanSolve - (1 / 10 : ℚ) • sourceGram).PosSemidef := by
  intro positive
  have entry := positive.diag_nonneg (i := (1 : Fin 2))
  norm_num [fan_active_loss, sourceGram] at entry

def startingMass : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1 / 3, 0, 0, -1 / 6, 0;
    0, 1 / 3, 0, 0, 0;
    0, 0, 1 / 3, 0, 1 / 6;
    -1 / 6, 0, 0, 1 / 3, 0;
    0, 0, 1 / 6, 0, 1 / 3]

/-- The full starting template mass has lower bound I/6. -/
theorem starting_mass_lower :
    (startingMass - (1 / 6 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ)).PosSemidef := by
  let factor : Matrix (Fin 3) (Fin 5) ℚ :=
    !![1, 0, 0, -1, 0;
       0, 1, 0, 0, 0;
       0, 0, 1, 0, 1]
  let weights : Fin 3 → ℚ := fun _ => 1 / 6
  have factored :
      startingMass - (1 / 6 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) =
        factorᵀ * diagonal weights * factor := by
    simp only [startingMass, factor, weights, ← Matrix.mulᵣ_eq]
    decide +kernel
  rw [factored]
  apply psd_of_diagonal_factor
  intro i
  norm_num [weights]

end Max.WhitneyTemplateAngleChecks

/-- info: 'Max.WhitneyTemplateAngleChecks.diagonal_one_sixteenth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTemplateAngleChecks.diagonal_one_sixteenth

/-- info: 'Max.WhitneyTemplateAngleChecks.fan_one_sixteenth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTemplateAngleChecks.fan_one_sixteenth

/-- info: 'Max.WhitneyTemplateAngleChecks.fan_one_tenth_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTemplateAngleChecks.fan_one_tenth_fails
