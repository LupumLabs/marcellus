import Navier.ProbeImpedance.Certificate
import Navier.ProbeImpedance.ClosureControl
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The open and closed length-two arms, each with its actual outlet branch. -/

namespace Navier.ProbeImpedance.Regressions

open LocalVelocity
open scoped BigOperators

noncomputable section

private def vector {α : Type} (values : List α) : Fin values.length → α := values.get

private theorem sum_four (f : Fin 4 → ℝ) : (∑ e, f e) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem sum_eight (f : Fin 8 → ℝ) :
    (∑ e, f e) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem sum_ten (f : Fin 10 → ℝ) :
    (∑ e, f e) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- Vertex 8 is the far bridge between the two long arms. Vertex 7 is the outlet
cell reached by one branch from vertex 4. -/
private def closedGraph : GroundedGraph (Fin 9) (Fin 10) where
  tail := vector [0, 1, 2, 3, 4, 8, 5, 6, 4, 7]
  head := vector [some 1, some 2, some 3, some 4, some 8, some 5, some 6, some 0, some 7, none]
  conductance e := if e = 9 then 2 else 1
  conductance_pos e := by split <;> norm_num

private def openGraph : GroundedGraph (Fin 8) (Fin 8) where
  tail := vector [0, 1, 2, 3, 5, 6, 4, 7]
  head := vector [some 1, some 2, some 3, some 4, some 6, some 0, some 7, none]
  conductance e := if e = 7 then 2 else 1
  conductance_pos e := by split <;> norm_num

private def leftLoad : Fin 9 → ℝ := vector [-1, 1, 0, 0, 0, 0, 0, 0, 0]
private def rightLoad : Fin 9 → ℝ := vector [0, -1, 1, 0, 0, 0, 0, 0, 0]
private def leftPotential : Fin 9 → ℝ := vector [-1/2, 3/8, 1/4, 1/8, 0, -1/4, -3/8, 0, -1/8]
private def rightPotential : Fin 9 → ℝ := vector [-1/2, -5/8, 1/4, 1/8, 0, -1/4, -3/8, 0, -1/8]

private def leftCurrent : Fin 10 → ℝ := vector [-7/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 0, 0]
private def rightCurrent : Fin 10 → ℝ := vector [1/8, -7/8, 1/8, 1/8, 1/8, 1/8, 1/8, 1/8, 0, 0]

private theorem closed_left_current : closedGraph.ohmicCurrent leftPotential = leftCurrent := by
  funext e
  fin_cases e <;> norm_num [closedGraph, leftPotential, leftCurrent, GroundedGraph.ohmicCurrent,
    GroundedGraph.drop, vector, List.get, Fin.ext_iff]

private theorem closed_right_current : closedGraph.ohmicCurrent rightPotential = rightCurrent := by
  funext e
  fin_cases e <;> norm_num [closedGraph, rightPotential, rightCurrent, GroundedGraph.ohmicCurrent,
    GroundedGraph.drop, vector, List.get, Fin.ext_iff]

private theorem closed_left_solves : closedGraph.apply leftPotential = leftLoad := by
  rw [GroundedGraph.apply, closed_left_current]
  funext v
  simp only [GroundedGraph.divergence, sum_ten]
  fin_cases v <;>
    norm_num [closedGraph, leftCurrent, leftLoad, GroundedGraph.incidence, vector, List.get, Fin.ext_iff]

private theorem closed_right_solves : closedGraph.apply rightPotential = rightLoad := by
  rw [GroundedGraph.apply, closed_right_current]
  funext v
  simp only [GroundedGraph.divergence, sum_ten]
  fin_cases v <;>
    norm_num [closedGraph, rightCurrent, rightLoad, GroundedGraph.incidence, vector, List.get, Fin.ext_iff]

private def alignedPotential : Fin 9 → ℝ := combine (1/2) (1/2) leftPotential rightPotential
private def contrastPotential : Fin 9 → ℝ := combine (1/2) (-1/2) leftPotential rightPotential
private def alignedLoad : Fin 9 → ℝ := combine (1/2) (1/2) leftLoad rightLoad
private def contrastLoad : Fin 9 → ℝ := combine (1/2) (-1/2) leftLoad rightLoad

private theorem closed_aligned_solves : closedGraph.apply alignedPotential = alignedLoad := by
  rw [alignedPotential, alignedLoad, apply_combine, closed_left_solves, closed_right_solves]

private theorem closed_contrast_solves : closedGraph.apply contrastPotential = contrastLoad := by
  rw [contrastPotential, contrastLoad, apply_combine, closed_left_solves, closed_right_solves]

private theorem aligned_energy : closedGraph.potentialEnergy alignedPotential = 3/8 := by
  rw [← pairing_apply, closed_aligned_solves]
  norm_num [pairing, alignedPotential, alignedLoad, combine, leftPotential, rightPotential,
    leftLoad, rightLoad, Fin.sum_univ_succ, vector, List.get]

private theorem contrast_energy : closedGraph.potentialEnergy contrastPotential = 1/2 := by
  rw [← pairing_apply, closed_contrast_solves]
  norm_num [pairing, contrastPotential, contrastLoad, combine, leftPotential, rightPotential,
    leftLoad, rightLoad, Fin.sum_univ_succ, vector, List.get]

/-- Exact diagonals alone underestimate the signed contrast. The omitted cross term
turns a strict rejection at squared allowance 4/9 into a false acceptance. -/
theorem discarded_cross_term_false_accept :
    closedGraph.potentialEnergy leftPotential = 7/8 ∧
    closedGraph.potentialEnergy rightPotential = 7/8 ∧
    transfer closedGraph (closedGraph.ohmicCurrent leftPotential)
      (closedGraph.ohmicCurrent rightPotential) = -1/8 ∧
    (1/2 : ℝ) ^ 2 * closedGraph.potentialEnergy leftPotential +
      (-1/2 : ℝ) ^ 2 * closedGraph.potentialEnergy rightPotential < 4/9 ∧
    4/9 < closedGraph.potentialEnergy contrastPotential := by
  have left : closedGraph.potentialEnergy leftPotential = 7/8 := by
    rw [← pairing_apply, closed_left_solves]
    norm_num [pairing, leftPotential, leftLoad, Fin.sum_univ_succ, vector, List.get]
  have right : closedGraph.potentialEnergy rightPotential = 7/8 := by
    rw [← pairing_apply, closed_right_solves]
    norm_num [pairing, rightPotential, rightLoad, Fin.sum_univ_succ, vector, List.get]
  refine ⟨left, right, ?_, ?_, ?_⟩
  · calc
      _ = ∑ e, closedGraph.drop leftPotential e * closedGraph.ohmicCurrent rightPotential e := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [GroundedGraph.ohmicCurrent]
        field_simp [(closedGraph.conductance_pos e).ne']
      _ = pairing leftPotential rightLoad := by
        rw [← closedGraph.integration_by_parts, ← GroundedGraph.apply, closed_right_solves]
      _ = -1/8 := by norm_num [pairing, leftPotential, rightLoad, Fin.sum_univ_succ, vector, List.get]
  · norm_num [left, right]
  · norm_num [contrast_energy]

private def openLoad : Fin 8 → ℝ := vector [-1/2, 0, 1/2, 0, 0, 0, 0, 0]
private def openPotential : Fin 8 → ℝ := vector [-1, -1/2, 0, 0, 0, -1, -1, 0]
private def initialPatch : Finset (Fin 8) := {0, 1, 2, 3, 6}
private def wiredTrial : Fin 8 → ℝ := vector [-1/3, 0, 1/3, 1/6, 0, 0, -1/6, 0]

private def openCurrent : Fin 8 → ℝ := vector [-1/2, -1/2, 0, 0, 0, 0, 0, 0]

private theorem open_current : openGraph.ohmicCurrent openPotential = openCurrent := by
  funext e
  fin_cases e <;> norm_num [openGraph, openPotential, openCurrent, GroundedGraph.ohmicCurrent,
    GroundedGraph.drop, vector, List.get, Fin.ext_iff]

private theorem open_solves : openGraph.apply openPotential = openLoad := by
  rw [GroundedGraph.apply, open_current]
  funext v
  simp only [GroundedGraph.divergence, sum_eight]
  fin_cases v <;>
    norm_num [openGraph, openCurrent, openLoad, GroundedGraph.incidence, vector, List.get, Fin.ext_iff]

private theorem wired_trial_supported : zeroExtend initialPatch wiredTrial = wiredTrial := by
  funext v
  fin_cases v <;> norm_num [zeroExtend, initialPatch, wiredTrial, vector, List.get, Fin.ext_iff]

private theorem wired_stationary (v : Fin 8) (member : v ∈ initialPatch) :
    openGraph.apply (zeroExtend initialPatch wiredTrial) v = openLoad v := by
  have flow : openGraph.ohmicCurrent wiredTrial = vector [-1/3, -1/3, 1/6, 1/6, 1/6, 1/6, 0, 0] := by
    funext e
    fin_cases e <;> norm_num [openGraph, wiredTrial, GroundedGraph.ohmicCurrent,
      GroundedGraph.drop, vector, List.get, Fin.ext_iff]
  rw [wired_trial_supported, GroundedGraph.apply, flow]
  simp only [GroundedGraph.divergence, sum_eight]
  fin_cases v <;> norm_num [initialPatch, Fin.ext_iff] at member
  all_goals norm_num [openGraph, openLoad, GroundedGraph.incidence, vector, List.get, Fin.ext_iff]

/-- The zero-extended wired potential has value 1/3, strictly below the true
open-graph value 1/2. Using it as an upper bound would falsely pass 4/9. -/
theorem wired_lower_false_accept :
    2 * pairing (zeroExtend initialPatch wiredTrial) openLoad -
      openGraph.potentialEnergy (zeroExtend initialPatch wiredTrial) = 1/3 ∧
    (∀ contender, 2 * pairing (zeroExtend initialPatch contender) openLoad -
      openGraph.potentialEnergy (zeroExtend initialPatch contender) ≤ 1/3) ∧
    openGraph.potentialEnergy openPotential = 1/2 ∧
    2 * pairing (zeroExtend initialPatch wiredTrial) openLoad -
      openGraph.potentialEnergy (zeroExtend initialPatch wiredTrial) < 4/9 ∧
    4/9 < openGraph.potentialEnergy openPotential := by
  have wired : 2 * pairing (zeroExtend initialPatch wiredTrial) openLoad -
      openGraph.potentialEnergy (zeroExtend initialPatch wiredTrial) = 1/3 := by
    rw [wired_trial_supported]
    norm_num [pairing, openGraph, wiredTrial, openLoad, GroundedGraph.potentialEnergy,
      GroundedGraph.drop, Fin.sum_univ_succ, vector, List.get, Fin.ext_iff]
  have full : openGraph.potentialEnergy openPotential = 1/2 := by
    rw [← pairing_apply, open_solves]
    norm_num [pairing, openPotential, openLoad, Fin.sum_univ_succ, vector, List.get]
  refine ⟨wired, ?_, full, by norm_num [wired], by norm_num [full]⟩
  intro contender
  rw [← wired]
  exact wired_trial_maximizes openGraph initialPatch wiredTrial contender openLoad wired_stationary

private def alignedError : Fin 9 → ℝ := combine (1/8) 0 alignedPotential alignedPotential
private def alignedCutCurrent : Fin 10 → ℝ := combine (1/2) (1/2) leftCurrent rightCurrent
private def alignedDirectCurrent : Fin 10 → ℝ := vector [-1/2, -1/2, 0, 0, 0, 0, 0, 0, 0, 0]

/-- On the same trial a feasible expanded cut avoids the outlet branch and passes
the squared allowance 1/400, while the direct feasible witness exceeds it. -/
theorem aligned_cut_passes_direct_refuses :
    closedGraph.divergence alignedCutCurrent = alignedLoad ∧
    alignedCutCurrent 8 = 0 ∧ alignedCutCurrent 9 = 0 ∧
    closedGraph.divergence alignedDirectCurrent = alignedLoad ∧
    pairing alignedError alignedLoad = 3/64 ∧
    closedGraph.potentialEnergy alignedError * closedGraph.currentEnergy alignedCutCurrent = 9/4096 ∧
    closedGraph.potentialEnergy alignedError * closedGraph.currentEnergy alignedDirectCurrent = 3/1024 ∧
    closedGraph.potentialEnergy alignedError * closedGraph.currentEnergy alignedCutCurrent < 1/400 ∧
    1/400 < closedGraph.potentialEnergy alignedError * closedGraph.currentEnergy alignedDirectCurrent := by
  have leftBalance : closedGraph.divergence leftCurrent = leftLoad := by
    simpa only [GroundedGraph.apply, closed_left_current] using closed_left_solves
  have rightBalance : closedGraph.divergence rightCurrent = rightLoad := by
    simpa only [GroundedGraph.apply, closed_right_current] using closed_right_solves
  have cutBalance : closedGraph.divergence alignedCutCurrent = alignedLoad := by
    rw [alignedCutCurrent, divergence_combine, leftBalance, rightBalance, alignedLoad]
  have directBalance : closedGraph.divergence alignedDirectCurrent = alignedLoad := by
    funext v
    simp only [GroundedGraph.divergence, sum_ten]
    fin_cases v <;> norm_num [closedGraph, alignedDirectCurrent, alignedLoad, leftLoad, rightLoad,
      combine, GroundedGraph.incidence, vector, List.get, Fin.ext_iff]
  have primal : closedGraph.potentialEnergy alignedError = 3/512 := by
    rw [← pairing_apply, alignedError, apply_combine, closed_aligned_solves]
    norm_num [pairing, alignedPotential, alignedLoad, leftPotential, rightPotential,
      leftLoad, rightLoad, combine, Fin.sum_univ_succ, vector, List.get]
  have cut : closedGraph.currentEnergy alignedCutCurrent = 3/8 := by
    norm_num [closedGraph, alignedCutCurrent, leftCurrent, rightCurrent, combine,
      GroundedGraph.currentEnergy, sum_ten, vector, List.get, Fin.ext_iff]
  have direct : closedGraph.currentEnergy alignedDirectCurrent = 1/2 := by
    norm_num [closedGraph, alignedDirectCurrent, GroundedGraph.currentEnergy,
      sum_ten, vector, List.get, Fin.ext_iff]
  refine ⟨cutBalance, ?_, ?_, directBalance, ?_, by norm_num [primal, cut],
    by norm_num [primal, direct], by norm_num [primal, cut], by norm_num [primal, direct]⟩
  · norm_num [alignedCutCurrent, leftCurrent, rightCurrent, combine, vector, List.get]
  · norm_num [alignedCutCurrent, leftCurrent, rightCurrent, combine, vector, List.get]
  · norm_num [pairing, alignedError, alignedPotential, alignedLoad, leftPotential, rightPotential,
      leftLoad, rightLoad, combine, Fin.sum_univ_succ, vector, List.get]

/-- A residual inverse-orthogonal to the aligned goal has zero signed goal error
even though the best uncorrected energy product is positive. -/
theorem inverse_orthogonal_product_floor :
    closedGraph.apply contrastPotential = contrastLoad ∧
    pairing contrastPotential alignedLoad = 0 ∧
    closedGraph.potentialEnergy contrastPotential * closedGraph.potentialEnergy alignedPotential = 3/16 := by
  refine ⟨closed_contrast_solves, ?_, ?_⟩
  · norm_num [pairing, contrastPotential, alignedLoad, combine, leftPotential, rightPotential,
      leftLoad, rightLoad, Fin.sum_univ_succ, vector, List.get]
  · norm_num [contrast_energy, aligned_energy]

private def outletCycle : GroundedGraph (Fin 3) (Fin 4) where
  tail := vector [0, 1, 0, 2]
  head := vector [some 1, some 2, none, none]
  conductance e := if 2 ≤ e then 2 else 1
  conductance_pos e := by split <;> norm_num

private def outletPotential : Fin 3 → ℝ := vector [-1/6, 0, 1/6]
private def outletLoad : Fin 3 → ℝ := vector [-1/2, 0, 1/2]

/-- A balanced load can send opposite currents through two genuine outlets. -/
theorem balanced_load_uses_ground_return :
    outletCycle.apply outletPotential = outletLoad ∧
    (∑ v, outletLoad v) = 0 ∧
    outletCycle.ohmicCurrent outletPotential 2 = -1/3 ∧
    outletCycle.ohmicCurrent outletPotential 3 = 1/3 ∧
    outletCycle.potentialEnergy outletPotential = 1/6 := by
  have solves : outletCycle.apply outletPotential = outletLoad := by
    have flow : outletCycle.ohmicCurrent outletPotential = vector [-1/6, -1/6, -1/3, 1/3] := by
      funext e
      fin_cases e <;> norm_num [GroundedGraph.ohmicCurrent, GroundedGraph.drop, outletCycle,
        outletPotential, vector, List.get, Fin.le_def]
    rw [GroundedGraph.apply, flow]
    funext v
    simp only [GroundedGraph.divergence, sum_four]
    have ground (w : Fin 3) : none ≠ some w := (Option.some_ne_none w).symm
    fin_cases v <;> norm_num [outletCycle, outletLoad, GroundedGraph.incidence, vector, List.get,
      Fin.ext_iff, ground]
  refine ⟨solves, ?_, ?_, ?_, ?_⟩
  · norm_num [outletLoad, Fin.sum_univ_succ, vector, List.get]
  · norm_num [GroundedGraph.ohmicCurrent, GroundedGraph.drop, outletCycle, outletPotential,
      vector, List.get, Fin.le_def]
  · norm_num [GroundedGraph.ohmicCurrent, GroundedGraph.drop, outletCycle, outletPotential,
      vector, List.get, Fin.le_def]
  · rw [← pairing_apply, solves]
    norm_num [pairing, outletPotential, outletLoad, Fin.sum_univ_succ, vector, List.get]

end

end Navier.ProbeImpedance.Regressions
