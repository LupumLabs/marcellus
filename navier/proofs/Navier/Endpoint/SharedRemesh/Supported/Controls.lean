import Navier.Endpoint.SharedRemesh.Supported.Exact
import Navier.Endpoint.SharedRemesh.Supported.Slots

/-! Exact amount controls for the slot reduction and the portable dual. -/

namespace Navier.Endpoint.SharedRemesh.Supported.Controls

open JointProbeBudget

set_option autoImplicit false
set_option warningAsError true

private abbrev twoLevelEdge (j : Fin 4) (i : Fin 3) : Prop :=
  i.val = 0 ∨ (i.val = 1 ∧ j.val ≠ 3) ∨ (i.val = 2 ∧ j.val = 3)

private def doubledTwoLevel : WordProblem 3 2 where
  allowed j i := decide (twoLevelEdge j i)
  sourceActual := ![2, 2, 6, 6]
  sourceReference := ![6, 6, 2, 2]
  targetActual := ![8, 5, 3]
  targetReference := ![8, 7, 1]

private def halfTransfer : Primal 3 2 where
  denominator := 2
  numerator := ![![1, 1, 1, 1], ![1, 1, 1, 0], ![0, 0, 0, 1]]

/-- Clear denominators in the archive amounts without changing the shared map. -/
theorem fractional_primal_replay : doubledTwoLevel.checkPrimal halfTransfer = true := by decide

-- Exchanging two equal source pairs preserves the amount equations.
theorem blocked_entries_refused :
    let swapped : Primal 3 2 := ⟨2, ![![1, 1, 1, 1], ![1, 1, 0, 1], ![0, 0, 1, 0]]⟩
    ({ doubledTwoLevel with allowed := fun _ _ => true }).checkPrimal swapped = true ∧
      doubledTwoLevel.checkPrimal swapped = false := by decide

theorem zero_denominator_refused :
    doubledTwoLevel.checkPrimal ⟨0, fun _ _ => 0⟩ = false := by decide

noncomputable section

/-- The report's `two_levels_noncactus_restricted` instance. -/
def twoLevelProblem : Problem 3 2 where
  allowed := twoLevelEdge
  sourceActual := ![1, 1, 3, 3]
  sourceReference := ![3, 3, 1, 1]
  targetActual := ![4, 5 / 2, 3 / 2]
  targetReference := ![4, 7 / 2, 1 / 2]
  sourceActual_nonneg j := by fin_cases j <;> norm_num
  sourceReference_nonneg j := by fin_cases j <;> norm_num
  targetActual_nonneg i := by fin_cases i <;> norm_num
  targetReference_nonneg i := by fin_cases i <;> norm_num

private def twoLevels : Levels 2 where
  lower := ![1 / 4, 1 / 4, 3 / 4]
  upper := ![3 / 4, 3 / 4, 3 / 4]
  ordered i := by fin_cases i <;> norm_num

private def twoLevelLower : Flow 3 2 := ![![2, 2, 0, 0], ![2, 2, 0, 0], ![0, 0, 0, 2]]
private def twoLevelUpper : Flow 3 2 := ![![0, 0, 2, 2], ![0, 0, 2, 0], ![0, 0, 0, 0]]

theorem fractional_slot_control :
    ∃ T : Transfer 3 2, twoLevelProblem.Transfers T := by
  have cover : twoLevelProblem.LevelsCover twoLevels := by
    intro j i h
    fin_cases j <;> fin_cases i <;>
      norm_num [twoLevelProblem, twoLevelEdge, Problem.ReducedEdge, Problem.sourceMass, Problem.targetMass] at h
    all_goals norm_num [twoLevelProblem, twoLevels, Problem.composition, Problem.sourceMass]
  apply (Problem.transfer_exists_iff_slots cover).mpr
  refine ⟨?_, ?_, twoLevelLower, twoLevelUpper, ?_⟩
  · intro j hj
    fin_cases j <;> norm_num [twoLevelProblem, Problem.sourceMass] at hj
  · intro i
    fin_cases i <;> norm_num [twoLevelProblem, twoLevels, Problem.targetMass]
  · constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [twoLevelLower]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [twoLevelUpper]
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [twoLevelLower] at h
      all_goals norm_num [twoLevelProblem, twoLevelEdge, twoLevels, Problem.ReducedEdge, Problem.composition,
        Problem.sourceMass, Problem.targetMass]
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [twoLevelUpper] at h
      all_goals norm_num [twoLevelProblem, twoLevelEdge, twoLevels, Problem.ReducedEdge, Problem.composition,
        Problem.sourceMass, Problem.targetMass]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ, twoLevelLower, twoLevelUpper,
        twoLevelProblem, Problem.sourceMass]
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, twoLevelLower, twoLevelProblem,
        twoLevels, Problem.lowerDemand, Problem.targetMass]
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, twoLevelUpper, twoLevelProblem,
        twoLevels, Problem.upperDemand, Problem.targetMass]

private def zeroProblem (edgeAtZero : Prop) : Problem 1 1 where
  allowed j i := (j.val = 0 ∧ i.val = 0) ∨ (j.val = 1 ∧ i.val = 1 ∧ edgeAtZero)
  sourceActual := ![1, 0]
  sourceReference := ![1, 0]
  targetActual := ![1, 0]
  targetReference := ![1, 0]
  sourceActual_nonneg j := by fin_cases j <;> norm_num
  sourceReference_nonneg j := by fin_cases j <;> norm_num
  targetActual_nonneg i := by fin_cases i <;> norm_num
  targetReference_nonneg i := by fin_cases i <;> norm_num

/-- The zero source and target have no combined flow. Their original edge
determines whether the zero source can complete its stochastic column. -/
theorem zero_source_neighbor_control (edgeAtZero : Prop) :
    let P := zeroProblem edgeAtZero
    (∃ f, P.CombinedFlow f) ∧ ((∃ T : Transfer 1 1, P.Transfers T) ↔ edgeAtZero) := by
  dsimp only
  let f : Flow 1 1 := ![![2, 0], ![0, 0]]
  have hf : (zeroProblem edgeAtZero).CombinedFlow f := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [f]
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [zeroProblem] at h
      all_goals norm_num [f]
    · intro j
      fin_cases j <;> norm_num [Fin.sum_univ_succ, zeroProblem, f, Problem.sourceMass]
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, zeroProblem, f, Problem.targetMass]
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, zeroProblem, f, Problem.composition, Problem.sourceMass]
  refine ⟨⟨f, hf⟩, ?_⟩
  constructor
  · rintro ⟨T, h⟩
    obtain ⟨i, hi⟩ := h.hasNeighbor 1
    fin_cases i <;> norm_num [zeroProblem] at hi
    exact hi
  · intro he
    apply ((zeroProblem edgeAtZero).transfer_exists_iff_combinedFlow).mpr
    refine ⟨?_, f, hf⟩
    intro j hj
    fin_cases j
    · norm_num [zeroProblem, Problem.sourceMass] at hj
    · exact ⟨1, Or.inr ⟨rfl, rfl, he⟩⟩

/-- Strict horizontal overlap of the five equal source strips and the two
equal target strips. Both partitions have the common vertical interval `[0, 1]`. -/
private abbrev stripOverlap (j : Fin 5) (i : Fin 2) : Prop :=
  max ((j.val : ℚ) / 5) ((i.val : ℚ) / 2) <
    min (((j.val : ℚ) + 1) / 5) (((i.val : ℚ) + 1) / 2)

def fiveSourceWords : WordProblem 4 1 where
  allowed j i := decide (2 * j.val < 5 * (i.val + 1) ∧ 5 * i.val < 2 * (j.val + 1))
  sourceActual := ![0, 2, 3, 6, 5]
  sourceReference := ![5, 6, 3, 2, 0]
  targetActual := ![4, 12]
  targetReference := ![12, 4]

def fiveSourceProblem : Problem 4 1 := fiveSourceWords.toProblem

theorem five_source_interval_edges (j : Fin 5) (i : Fin 2) :
    fiveSourceProblem.allowed j i ↔ stripOverlap j i := by
  fin_cases j <;> fin_cases i <;>
    norm_num [fiveSourceProblem, WordProblem.toProblem, fiveSourceWords, stripOverlap, max_def, min_def]

private def fiveSourceDual : Dual 4 1 := ⟨![2, 1], ![0, 1], ![0, 4, 6, 8, 5]⟩

theorem five_source_dual_replay : fiveSourceWords.checkDual fiveSourceDual = true := by decide

theorem nonstrict_dual_refused :
    fiveSourceWords.checkDual { fiveSourceDual with sourceUpper := ![1, 4, 6, 8, 5] } = false := by
  decide

/-- The two target rows have score 24, above the sum 23 of eligible
source maxima for the report's five-source interval tree. -/
theorem five_source_tree_infeasible :
    ¬ ∃ T : Transfer 4 1, fiveSourceProblem.Transfers T :=
  fiveSourceWords.checkDual_sound fiveSourceDual five_source_dual_replay

end
end Navier.Endpoint.SharedRemesh.Supported.Controls
