import Navier.GroundedCancellation.Words
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Finite controls for the original-row calculation. The sign reversal uses
weighted shunts. The word control uses shared and outlet conductances without
claiming an induced voxel geometry. -/

namespace Navier.GroundedCancellation.Controls

open LocalVelocity ProbeImpedance
open scoped BigOperators

noncomputable section

private def vector {α : Type} (values : List α) : Fin values.length → α := values.get

private theorem noHead {α : Type} (v : α) : none ≠ some v := (Option.some_ne_none v).symm

private theorem sum_three {α : Type} [AddCommMonoid α] (f : Fin 3 → α) :
    (∑ e, f e) = f 0 + (f 1 + f 2) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private def twoNode (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : GroundedGraph (Fin 2) (Fin 3) where
  tail := vector [0, 0, 1]
  head := vector [some 1, none, none]
  conductance := vector [1, a, b]
  conductance_pos e := by
    fin_cases e <;> simp [vector, List.get, ha, hb]

private theorem twoDivergence {a b : ℝ} {ha : 0 < a} {hb : 0 < b} (flow : Fin 3 → ℝ) :
    (twoNode a b ha hb).divergence flow = vector [flow 0 + flow 1, -flow 0 + flow 2] := by
  funext v
  simp only [GroundedGraph.divergence, sum_three]
  fin_cases v <;>
    norm_num [twoNode, GroundedGraph.incidence, vector, List.get, Fin.ext_iff] <;> simp

private theorem twoApply {a b : ℝ} {ha : 0 < a} {hb : 0 < b} (x y : ℝ) :
    (twoNode a b ha hb).apply (vector [x, y]) =
      vector [(1 + a) * x - y, (1 + b) * y - x] := by
  rw [GroundedGraph.apply, twoDivergence]
  funext v
  fin_cases v <;>
    norm_num [GroundedGraph.ohmicCurrent, GroundedGraph.drop, twoNode, vector, List.get] <;> ring

private def trial : Fin 2 → ℝ := vector [4 / 5, 3 / 5]
private def solved : Fin 2 → ℝ := vector [3 / 5, 4 / 5]
private def goal : Fin 2 → ℝ := vector [1, -1]

private def weighted : Problem (Fin 2) (Fin 3) :=
  ⟨twoNode 2 1 (by norm_num) (by norm_num), fun _ => 1, goal, 0, trial, fun _ => 0⟩

private theorem weightedSolved : weighted.graph.apply solved = weighted.load := by
  change (twoNode 2 1 (by norm_num) (by norm_num)).apply (vector [3 / 5, 4 / 5]) = _
  rw [twoApply]
  funext v
  fin_cases v <;> norm_num [weighted, vector, List.get]

/-- The approximate terminal equations are solved exactly and give a positive
drop, while the original globally forced weighted graph has a negative drop. -/
theorem zero_terminal_residual_wrong_sign :
    (twoNode 1 2 (by norm_num) (by norm_num)).apply trial = weighted.load ∧
    weighted.graph.apply solved = weighted.load ∧
    0 < weighted.observation trial ∧ weighted.observation solved < 0 := by
  refine ⟨?_, weightedSolved, ?_, ?_⟩
  · rw [trial, twoApply]
    funext v
    fin_cases v <;> norm_num [weighted, vector, List.get]
  · norm_num [weighted, Problem.observation, pairing, goal, trial, Fin.sum_univ_two, vector, List.get]
  · norm_num [weighted, Problem.observation, pairing, goal, solved, Fin.sum_univ_two, vector, List.get]

private def coarseLeft : Fin 3 → ℝ := vector [0, -4 / 5, 3 / 5]
private def coarseRight : Fin 3 → ℝ := vector [1, 0, 0]

/-- Feasible currents routed using the shunts and the marked edge can leave
both signs in the marginal interval on the same original problem. -/
theorem feasible_evidence_can_remain_unresolved :
    weighted.graph.divergence coarseLeft = weighted.primalResidual ∧
    weighted.graph.divergence coarseRight = weighted.dualResidual ∧
    let center := weighted.correctedCenter + transfer weighted.graph coarseLeft coarseRight / 2
    let radius := Real.sqrt
      (weighted.graph.currentEnergy coarseLeft * weighted.graph.currentEnergy coarseRight) / 2
    center - radius < 0 ∧ 0 < center + radius := by
  refine ⟨?_, ?_, ?_⟩
  · change (twoNode 2 1 (by norm_num) (by norm_num)).divergence coarseLeft =
      fun v => 1 - (twoNode 2 1 (by norm_num) (by norm_num)).apply trial v
    rw [twoDivergence, trial, twoApply]
    funext v
    fin_cases v <;> norm_num [coarseLeft, vector, List.get]
  · change (twoNode 2 1 (by norm_num) (by norm_num)).divergence coarseRight =
      fun v => goal v - (twoNode 2 1 (by norm_num) (by norm_num)).apply (fun _ => 0) v
    have zero : (fun _ : Fin 2 => (0 : ℝ)) = vector [0, 0] := by
      funext v
      fin_cases v <;> rfl
    rw [twoDivergence, zero, twoApply]
    funext v
    fin_cases v <;> norm_num [coarseRight, goal, vector, List.get]
  · have center : weighted.correctedCenter = 1 / 5 := by
      norm_num [weighted, Problem.correctedCenter, Problem.observation, pairing,
        trial, goal, Fin.sum_univ_two, vector, List.get]
    have cross : transfer weighted.graph coarseLeft coarseRight = 0 := by
      norm_num [weighted, transfer, twoNode, coarseLeft, coarseRight, Fin.sum_univ_succ,
        vector, List.get]
    have energies : weighted.graph.currentEnergy coarseLeft *
        weighted.graph.currentEnergy coarseRight = 17 / 25 := by
      norm_num [weighted, GroundedGraph.currentEnergy, twoNode, coarseLeft, coarseRight,
        Fin.sum_univ_succ, vector, List.get]
    dsimp only
    rw [center, cross, energies]
    have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17 / 25)
    have nonneg := Real.sqrt_nonneg (17 / 25 : ℝ)
    constructor <;> nlinarith

private def faceGraph := twoNode 2 2 (by norm_num) (by norm_num)

private theorem faceConductance (e : Fin 3) :
    faceGraph.conductance e = if (faceGraph.head e).isNone then 2 else 1 := by
  fin_cases e <;> norm_num [faceGraph, twoNode, vector, List.get]

private def faceLoad : Fin 2 → ℤ := vector [1, 0]
private def faceGoal : Fin 2 → ℤ := vector [1, -1]
private def faceTrial : Fin 2 → ℤ := vector [3, 1]
private def faceLeft : Fin 3 → ℤ := vector [4, 12, 4]
private def faceRight : Fin 3 → ℤ := vector [12, 12, -12]
private def faceSolved : Fin 2 → ℝ := vector [3 / 8, 1 / 8]

/-- Keeping the signed cross term yields a strict decision with the native
conductance weights. Dropping that term from the center loses the decision
even if the diagonal product and the sharper half-radius are retained. -/
theorem cross_term_preserves_decision :
    let C := correctedWord faceGraph 24 faceLoad faceGoal faceTrial (fun _ => 0)
    let L00 := gramWord faceGraph faceLeft faceLeft
    let L01 := gramWord faceGraph faceLeft faceRight
    let L11 := gramWord faceGraph faceRight faceRight
    (4 * C) ^ 2 < L00 * L11 ∧
    L00 * L11 < (4 * C + L01) ^ 2 ∧
    0 < pairing faceSolved (fun v => (faceGoal v : ℝ)) := by
  dsimp only
  have solves : faceGraph.apply faceSolved = fun v => (faceLoad v : ℝ) := by
    rw [faceGraph, faceSolved, twoApply]
    funext v
    fin_cases v <;> norm_num [faceLoad, vector, List.get]
  have leftBalance : outgoingWord faceGraph faceLeft = residualWord faceGraph 24 faceLoad faceTrial := by
    funext v
    simp only [outgoingWord, residualWord, operatorWord, sum_three]
    fin_cases v <;> norm_num [faceGraph, twoNode, faceLeft, faceLoad, faceTrial,
      vector, List.get, Fin.ext_iff, Option.isNone] <;> norm_num [noHead]
  have rightBalance : outgoingWord faceGraph faceRight =
      residualWord faceGraph 24 faceGoal (fun _ => 0) := by
    funext v
    simp only [outgoingWord, residualWord, operatorWord, sum_three]
    fin_cases v <;> norm_num [faceGraph, twoNode, faceRight, faceGoal,
      vector, List.get, Fin.ext_iff, Option.isNone] <;> norm_num [noHead]
  have diagonal : gramWord faceGraph faceLeft faceLeft * gramWord faceGraph faceRight faceRight =
      110592 := by
    norm_num [gramWord, doubledResistance, faceGraph, twoNode, faceLeft, faceRight, sum_three,
      vector, List.get, Option.isNone]
  have center : correctedWord faceGraph 24 faceLoad faceGoal faceTrial (fun _ => 0) = 48 := by
    norm_num [correctedWord, faceGoal, faceTrial, Fin.sum_univ_two, vector, List.get]
  have cross : gramWord faceGraph faceLeft faceRight = 192 := by
    norm_num [gramWord, doubledResistance, faceGraph, twoNode, faceLeft, faceRight, sum_three,
      vector, List.get, Option.isNone]
  refine ⟨by rw [center, diagonal]; norm_num, by rw [center, diagonal, cross]; norm_num, ?_⟩
  have bound := native_squared_error faceGraph faceConductance (by norm_num : (0 : ℤ) < 24)
    faceLoad faceGoal faceTrial (fun _ => 0) faceLeft faceRight faceSolved solves leftBalance rightBalance
  have margin : gramWord faceGraph faceLeft faceLeft * gramWord faceGraph faceRight faceRight <
      centerNumerator faceGraph 24 faceLoad faceGoal faceTrial (fun _ => 0) faceLeft faceRight ^ 2 := by
    rw [centerNumerator, diagonal, center, cross]
    norm_num
  exact (native_strict_sign (by norm_num) bound margin).1 (by
    rw [centerNumerator, center, cross]
    norm_num)

/-- Touching zero with nonzero radius allows both zero and a strict positive
value for the same scaled square inequality. -/
theorem touching_zero_is_not_exact_zero :
    ((4 : ℝ) * 0 - 1) ^ 2 ≤ 1 ∧
    ((4 : ℝ) * (1 / 2) - 1) ^ 2 ≤ 1 ∧
    (0 : ℝ) < 1 / 2 := by norm_num

end

end Navier.GroundedCancellation.Controls
