import Max.Whitney.ConservativeTransferCertificate
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact controls for joint observation preservation and the budget boundary. -/

namespace Max.ConservativeTransfer

open Matrix
open Max.MixedPairing (energy mixed)

set_option autoImplicit false

private theorem identity_positive (n : Nat) : (1 : Matrix (Fin n) (Fin n) ℚ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos isHermitian_one
  intro x nonzero
  rw [star_trivial, one_mulVec]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp nonzero))

private def redundant : Problem 1 2 2 where
  sourceMetric := 1
  targetMetric := 1
  sourceRows := !![1; 1]
  targetRows := !![1, 1; 1, 1]

private def redundantUpper : DualCertificate 1 2 2 where
  sourceLift := redundant.sourceRowsᵀ
  targetLift := redundant.targetRowsᵀ
  factorRows := 1
  factor := !![1, 1]
  weights := ![0]

private def redundantProbe : DualProbe 1 2 2 where
  covector := ![1, 0]
  sourceLift := ![1]
  targetLift := ![1, 1]

/-- Duplicating an observation leaves the sharp energy factor at one half. -/
theorem redundant_rows_sharp : redundant.Admits (1 / 2) ∧
    ∀ g, 0 ≤ g → g < 1 / 2 → ¬ redundant.Admits g := by
  refine ⟨redundant.admits_of_checkUpper (cert := redundantUpper) (identity_positive 1)
    (identity_positive 2) (by decide +kernel), ?_⟩
  intro g nonnegative below
  apply redundant.not_admits_of_checkObstruction (probe := redundantProbe) (identity_positive 1)
    (identity_positive 2)
  unfold Problem.checkObstruction
  refine decide_eq_true ⟨nonnegative, by decide +kernel, by decide +kernel, ?_⟩
  change g * energy (1 : Matrix (Fin 2) (Fin 2) ℚ) ![1, 1] <
    energy (1 : Matrix (Fin 1) (Fin 1) ℚ) ![1]
  norm_num [mixed, one_mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
  linarith only [below]

/-- Equality meets the upper budget. A forged metric solve cannot turn it into an obstruction. -/
theorem redundant_rows_obstruction_checks :
    redundant.checkObstruction (1 / 2) redundantProbe = false ∧
    redundant.checkObstruction (1 / 2) { redundantProbe with targetLift := 0 } = false ∧
    redundant.checkUpper (1 / 4) { redundantUpper with weights := ![-1 / 2] } = false :=
  by decide +kernel

private def unequalMetrics : Problem 1 1 1 where
  sourceMetric := 1 + 1
  targetMetric := (1 + 1) + 1
  sourceRows := 1
  targetRows := 1

private def unequalMetricsUpper : DualCertificate 1 1 1 where
  sourceLift := !![1 / 2]
  targetLift := !![1 / 3]
  factorRows := 1
  factor := !![1]
  weights := ![0]

private def unequalMetricsProbe : DualProbe 1 1 1 where
  covector := ![1]
  sourceLift := ![1 / 2]
  targetLift := ![1 / 3]

/-- Identical registration rows can force energy growth solely through a metric change. -/
theorem equal_rows_unequal_metrics : unequalMetrics.Admits (3 / 2) ∧ ¬ unequalMetrics.Admits 1 := by
  have identity := identity_positive 1
  have source : unequalMetrics.sourceMetric.PosDef := identity.add identity
  have target : unequalMetrics.targetMetric.PosDef := source.add identity
  exact ⟨unequalMetrics.admits_of_checkUpper (cert := unequalMetricsUpper) source target
      (by decide +kernel),
    unequalMetrics.not_admits_of_checkObstruction (probe := unequalMetricsProbe) source target
      (by decide +kernel)⟩

private def coupled (ε : ℚ) : Problem 2 2 2 where
  sourceMetric := 1
  targetMetric := 1
  sourceRows := 1
  targetRows := !![1, 0; 1, ε]

private def coupledProbe (ε : ℚ) : DualProbe 2 2 2 where
  covector := ![1, -1]
  sourceLift := ![1, -1]
  targetLift := ![0, -ε]

/-- The difference of two individually strong rows forces the energy cost
to diverge as their target representatives approach one another. -/
theorem coupled_rows_budget_lower {ε g : ℚ} (nonnegative : 0 ≤ g) (admits : (coupled ε).Admits g) :
    2 ≤ g * ε ^ 2 := by
  by_contra! below
  refine (coupled ε).not_admits_of_checkObstruction (probe := coupledProbe ε)
    (identity_positive 2) (identity_positive 2) ?_ admits
  unfold Problem.checkObstruction
  refine decide_eq_true ⟨nonnegative, by simp [coupled, coupledProbe], ?_, ?_⟩
  · ext i
    fin_cases i <;>
      norm_num [coupled, coupledProbe, mulVec, dotProduct, Fin.sum_univ_two]
  · change g * energy (1 : Matrix (Fin 2) (Fin 2) ℚ) ![0, -ε] <
      energy (1 : Matrix (Fin 2) (Fin 2) ℚ) ![1, -1]
    norm_num [mixed, dotProduct, Fin.sum_univ_two]
    simpa only [pow_two] using below

private def singleRow (i : Fin 2) : Problem 2 2 1 where
  sourceMetric := 1
  targetMetric := 1
  sourceRows := (coupled (1 / 2)).sourceRows.submatrix (fun _ => i) id
  targetRows := (coupled (1 / 2)).targetRows.submatrix (fun _ => i) id

private def singleRowUpper (i : Fin 2) (weight : ℚ) : DualCertificate 2 2 1 where
  sourceLift := (singleRow i).sourceRowsᵀ
  targetLift := (singleRow i).targetRowsᵀ
  factorRows := 1
  factor := !![1]
  weights := ![weight]

/-- Each row alone passes the unit budget. Their joint target map is invertible
and still admits no transfer at that budget. -/
theorem rowwise_unit_budget_is_insufficient : (singleRow 0).Admits 1 ∧ (singleRow 1).Admits 1 ∧
    (coupled (1 / 2)).targetRows.det ≠ 0 ∧ ¬ (coupled (1 / 2)).Admits 1 := by
  have positive := identity_positive 2
  refine ⟨(singleRow 0).admits_of_checkUpper (cert := singleRowUpper 0 0) positive positive
      (by decide +kernel),
    (singleRow 1).admits_of_checkUpper (cert := singleRowUpper 1 (1 / 4)) positive positive
      (by decide +kernel),
    by decide +kernel, ?_⟩
  intro admits
  have lower := coupled_rows_budget_lower (by norm_num) admits
  norm_num at lower

/-- At zero separation the same dual direction rules out every nonnegative budget. -/
theorem coincident_rows_no_budget {g : ℚ} (nonnegative : 0 ≤ g) : ¬ (coupled 0).Admits g := by
  intro admits
  have lower := coupled_rows_budget_lower nonnegative admits
  norm_num at lower

end Max.ConservativeTransfer
