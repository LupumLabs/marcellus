import Navier.ProbeImpedance.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact fixed-injection control on a 3 × 2 × 1 voxel graph. -/

namespace Navier.ProbeImpedance.ClosureControl

open LocalVelocity
open scoped BigOperators

noncomputable section

private def vector {α : Type} (values : List α) : Fin values.length → α := values.get

private theorem noHead {α : Type} (v : α) : none ≠ some v := (Option.some_ne_none v).symm

private theorem sum_nine (f : Fin 9 → ℝ) :
    (∑ e, f e) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- Vertices are ordered by `(x,y)` as `(0,0), (0,1), (1,0), (1,1), (2,0), (2,1)`,
with `z = 0` throughout. Edges 0 and 1 are the marked `y = 0` faces in increasing `x`.
Edges 2 and 3 are the `y = 1` faces in increasing `x`, 4 through 6 go from `y = 0`
to `y = 1` in increasing column order, and 7 and 8 lead from `x = 2` to ground. -/
def voxelGraph : GroundedGraph (Fin 6) (Fin 9) where
  tail := vector [0, 2, 1, 3, 0, 2, 4, 4, 5]
  head := vector [some 2, some 4, some 3, some 5, some 1, some 3, some 5, none, none]
  conductance e := if 7 ≤ e then 2 else 1
  conductance_pos e := by split <;> norm_num

def markedFaces : SealPair (Fin 9) := ⟨0, 1, by decide⟩

private theorem marked_conductances : voxelGraph.conductance markedFaces.left = 1 ∧
    voxelGraph.conductance markedFaces.right = 1 := by
  constructor <;> norm_num [voxelGraph, markedFaces, Fin.le_def]

/-- The two inlet voxels each receive one unit of prescribed current. -/
def injection : Fin 6 → ℝ := vector [1, 1, 0, 0, 0, 0]

def nominalPotential : Fin 6 → ℝ := vector [5/2, 5/2, 3/2, 3/2, 1/2, 1/2]

private theorem voxel_ohmic_current (x : Fin 6 → ℝ) :
    voxelGraph.ohmicCurrent x = vector [x 0 - x 2, x 2 - x 4, x 1 - x 3, x 3 - x 5,
      x 0 - x 1, x 2 - x 3, x 4 - x 5, 2 * x 4, 2 * x 5] := by
  funext e
  fin_cases e <;> norm_num [GroundedGraph.ohmicCurrent, GroundedGraph.drop, voxelGraph,
    vector, List.get, Fin.le_def]

private theorem voxel_divergence (flow : Fin 9 → ℝ) :
    voxelGraph.divergence flow = vector [flow 0 + flow 4, -flow 4 + flow 2,
      -flow 0 + flow 1 + flow 5, -flow 2 - flow 5 + flow 3,
      -flow 1 + flow 6 + flow 7, -flow 3 - flow 6 + flow 8] := by
  funext v
  simp only [GroundedGraph.divergence, sum_nine]
  fin_cases v <;>
    norm_num [voxelGraph, GroundedGraph.incidence, vector, List.get, Fin.ext_iff, noHead] <;> ring

theorem nominal_solves : voxelGraph.apply nominalPotential = injection := by
  rw [GroundedGraph.apply, voxel_ohmic_current, voxel_divergence]
  funext v
  fin_cases v <;> norm_num [nominalPotential, injection, vector, List.get]

theorem nominal_work : pairing nominalPotential injection = 5 := by
  norm_num [pairing, nominalPotential, injection, Fin.sum_univ_succ, vector, List.get]

theorem nominal_marked_drops : voxelGraph.drop nominalPotential 0 = 1 ∧
    voxelGraph.drop nominalPotential 1 = 1 := by
  constructor <;> norm_num [GroundedGraph.drop, voxelGraph, nominalPotential, vector, List.get]

private theorem nominal_marked_currents : voxelGraph.ohmicCurrent nominalPotential markedFaces.left = 1 ∧
    voxelGraph.ohmicCurrent nominalPotential markedFaces.right = 1 := by
  rw [voxel_ohmic_current]
  constructor <;> norm_num [markedFaces, nominalPotential, vector, List.get]

/-- Three quarters go directly across the left face. One quarter goes around
the square through `y = 1`, ending against the edge 5 orientation. -/
def leftTrial : Fin 9 → ℝ := vector [3/4, 0, 1/4, 0, 1/4, -1/4, 0, 0, 0]

/-- Three quarters go directly across the right face. One quarter goes around
the square through `y = 1`, starting along the edge 5 orientation. -/
def rightTrial : Fin 9 → ℝ := vector [0, 3/4, 0, 1/4, 0, 1/4, -1/4, 0, 0]

theorem left_trial_balanced : voxelGraph.divergence leftTrial = faceLoad voxelGraph markedFaces.left := by
  rw [voxel_divergence]
  funext v
  rw [faceLoad, marked_conductances.1, one_mul]
  fin_cases v <;>
    norm_num [leftTrial, voxelGraph, markedFaces, GroundedGraph.incidence, vector, List.get, Fin.ext_iff]

theorem right_trial_balanced : voxelGraph.divergence rightTrial = faceLoad voxelGraph markedFaces.right := by
  rw [voxel_divergence]
  funext v
  rw [faceLoad, marked_conductances.2, one_mul]
  fin_cases v <;>
    norm_num [rightTrial, voxelGraph, markedFaces, GroundedGraph.incidence, vector, List.get, Fin.ext_iff]

theorem trial_gram : voxelGraph.currentEnergy leftTrial = 3/4 ∧
    transfer voxelGraph leftTrial rightTrial = -1/16 ∧ voxelGraph.currentEnergy rightTrial = 3/4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [GroundedGraph.currentEnergy, transfer, sum_nine,
    leftTrial, rightTrial, voxelGraph, vector, List.get, Fin.le_def]

private theorem trial_margins :
    voxelGraph.conductance markedFaces.left - voxelGraph.currentEnergy leftTrial = 1/4 ∧
    -transfer voxelGraph leftTrial rightTrial = 1/16 ∧
    voxelGraph.conductance markedFaces.right - voxelGraph.currentEnergy rightTrial = 1/4 := by
  obtain ⟨left, cross, right⟩ := trial_gram
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [marked_conductances.1, marked_conductances.2, left, cross, right]

private theorem trial_margin_eq (a b : ℝ) :
    (1/4 : ℝ) * a^2 + 2 * a * b * (1/16) + (1/4) * b^2 =
      (3/16) * (a^2 + b^2) + (1/16) * (a + b)^2 := by ring

/-- The unit-conductance correction matrix `I - U` is positive in every nonzero direction. -/
theorem trial_margin_pos (a b : ℝ) (nonzero : a ≠ 0 ∨ b ≠ 0) :
    0 < (1/4 : ℝ) * a^2 + 2 * a * b * (1/16) + (1/4) * b^2 := by
  rw [trial_margin_eq]
  have squares : 0 < a^2 + b^2 := by
    rcases nonzero with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) squares) (mul_nonneg (by norm_num) (sq_nonneg _))

/-- The two correction coordinates solve `(I - U) y = (1, 1)` exactly. -/
def trialCorrection : SealingCorrection
    (voxelGraph.conductance markedFaces.left - voxelGraph.currentEnergy leftTrial)
    (-transfer voxelGraph leftTrial rightTrial)
    (voxelGraph.conductance markedFaces.right - voxelGraph.currentEnergy rightTrial)
    (voxelGraph.ohmicCurrent nominalPotential markedFaces.left)
    (voxelGraph.ohmicCurrent nominalPotential markedFaces.right) where
  left := 16/5
  right := 16/5
  nonneg a b := by
    rw [trial_margins.1, trial_margins.2.1, trial_margins.2.2, trial_margin_eq]
    exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  solvesLeft := by norm_num [trial_margins.1, trial_margins.2.1, nominal_marked_currents.1]
  solvesRight := by norm_num [trial_margins.2.1, trial_margins.2.2, nominal_marked_currents.2]

theorem corrected_work : pairing nominalPotential injection + trialCorrection.work = 57/5 := by
  rw [nominal_work]
  norm_num [trialCorrection, SealingCorrection.work, nominal_marked_currents.1, nominal_marked_currents.2]

def jointSealedPotential : Fin 6 → ℝ := vector [23/4, 19/4, 11/4, 11/4, 1/4, 3/4]

theorem joint_solves : (markedFaces.openGraph voxelGraph).apply jointSealedPotential = injection := by
  funext v
  rw [SealPair.openGraph_apply, GroundedGraph.apply, voxel_ohmic_current, voxel_divergence]
  fin_cases v <;> norm_num [jointSealedPotential, injection, voxelGraph, markedFaces,
    GroundedGraph.incidence, vector, List.get, Fin.ext_iff]

theorem joint_work_exact : pairing jointSealedPotential injection = 21/2 := by
  norm_num [pairing, jointSealedPotential, injection, Fin.sum_univ_succ, vector, List.get]

/-- Apply the common-current closure bound to the exact solve on the jointly sealed graph. -/
theorem joint_work_le : pairing jointSealedPotential injection ≤ 57/5 := by
  calc
    _ ≤ pairing nominalPotential injection + trialCorrection.work :=
      sealed_work_le voxelGraph markedFaces nominal_solves joint_solves left_trial_balanced
        right_trial_balanced trialCorrection
    _ = 57/5 := corrected_work

/-- The one-face control keeps all six active vertices, omitting only the specified edge. -/
def singleOpenGraph (face : Fin 9) : GroundedGraph (Fin 6) {e : Fin 9 // e ≠ face} where
  tail e := voxelGraph.tail e
  head e := voxelGraph.head e
  conductance e := voxelGraph.conductance e
  conductance_pos e := voxelGraph.conductance_pos e

private theorem single_openGraph_apply (face : Fin 9) (x : Fin 6 → ℝ) (v : Fin 6) :
    (singleOpenGraph face).apply x v = voxelGraph.apply x v -
      voxelGraph.incidence face v * voxelGraph.ohmicCurrent x face := by
  let term (e : Fin 9) := voxelGraph.incidence e v * voxelGraph.ohmicCurrent x e
  change (∑ e : {e : Fin 9 // e ≠ face}, term e) = (∑ e, term e) - term face
  rw [← Finset.sum_subtype (Finset.univ.erase face) (fun e => by simp) term]
  exact eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ term (Finset.mem_univ face))

def leftSealedPotential : Fin 6 → ℝ := vector [34/7, 27/7, 8/7, 13/7, 3/7, 4/7]

def rightSealedPotential : Fin 6 → ℝ := vector [17/4, 4, 7/2, 11/4, 1/4, 3/4]

/-- Exact single-face solves with the original fixed injection and ground outlets. -/
theorem single_seal_work :
    (singleOpenGraph 0).apply leftSealedPotential = injection ∧
    pairing leftSealedPotential injection = 61/7 ∧
    (singleOpenGraph 1).apply rightSealedPotential = injection ∧
    pairing rightSealedPotential injection = 33/4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v
    rw [single_openGraph_apply, GroundedGraph.apply, voxel_ohmic_current, voxel_divergence]
    fin_cases v <;> norm_num [leftSealedPotential, injection, voxelGraph, GroundedGraph.incidence,
      vector, List.get, Fin.ext_iff]
  · norm_num [pairing, leftSealedPotential, injection, Fin.sum_univ_succ, vector, List.get]
  · funext v
    rw [single_openGraph_apply, GroundedGraph.apply, voxel_ohmic_current, voxel_divergence]
    fin_cases v <;> norm_num [rightSealedPotential, injection, voxelGraph, GroundedGraph.incidence,
      vector, List.get, Fin.ext_iff]
  · norm_num [pairing, rightSealedPotential, injection, Fin.sum_univ_succ, vector, List.get]

end

end Navier.ProbeImpedance.ClosureControl
