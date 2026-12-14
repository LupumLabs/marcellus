import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Metric
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.SourceOriginal
import Navier.FreeSurfaceResponseCurl.Continuation.Source
import Navier.FreeSurfaceResponseResidualSource.TemporalTable

/-! Dense output of the re-solved wind cell, in both exact limbs. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Continuation
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseSource Capture
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.FreeSurfaceResponseResidualSource
open Navier.Semantics FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- The receipt supplies the original wind, geometry, and clock. The exact
states supply the interpolation nodes for the newly solved path. -/
structure Path where
  trajectory : Trajectory
  old : Wake.SplitState
  stages : Wake.SplitStages

def Path.wind (path : Path) : WindCell :=
  sourceWindCell path.trajectory.receipt path.trajectory.admitted

def Path.Forced (path : Path) : Prop := Wake.Forced path.wind path.old path.stages

def Path.endpoint (path : Path) : Wake.SplitState := Wake.endState path.wind path.stages

/-- The first impulse uses the stored receipt interpolant with a zero
inverse-root-two limb. -/
def Path.stored (c : Trajectory) : Path :=
  ⟨c, ⟨wordState c.receipt.source, ⟨0, 0⟩⟩,
    fun j => ⟨wordState (entry c.receipt.stages j), ⟨0, 0⟩⟩⟩

theorem Path.stored_endpoint (c : Trajectory) :
    (Path.stored c).endpoint = ⟨sourceBase c.receipt, ⟨0, 0⟩⟩ := by
  unfold Path.endpoint Wake.endState Path.wind Path.stored sourceBase Navier.FreeSurfaceResponseDetailSource.Commit.endpoint
  exact congrArg (fun j => (⟨wordState (entry c.receipt.stages j), ⟨0, 0⟩⟩ : Wake.SplitState)) (by
    change lastStage c.receipt.method = Navier.FreeSurfaceResponseDetailSource.Commit.endpointIndex c.receipt.method
    cases c.receipt.method <;> rfl)

def denseCoefficient (method : Method) (old first last : ℚ) (j : Fin 3) : ℚ :=
  ∑ v, TemporalTable.weight method j v * (![old, first, last] : Fin 3 → ℚ) v

private theorem denseCoefficient_euler (old first last : ℚ) (j : Fin 3) :
    denseCoefficient .BackwardEuler old first last j = (![old, first - old, 0] : Fin 3 → ℚ) j :=
  TemporalTable.euler_action ![old, first, last] j

private theorem denseCoefficient_radau (old first last : ℚ) (j : Fin 3) :
    denseCoefficient .RadauIIA old first last j = TemporalTable.radauCoefficients old first last j :=
  TemporalTable.radau_action ![old, first, last] j

private def stateCoefficient (method : Method) (old first last : StageState) (j : Fin 3) : StageState where
  velocity := fun s m ph i => denseCoefficient method (old.velocity s m ph i)
    (first.velocity s m ph i) (last.velocity s m ph i) j
  height := fun m ph => denseCoefficient method (old.height m ph) (first.height m ph) (last.height m ph) j

private theorem stateCoefficient_coordinate (method : Method) (old first last : StageState)
    (j m : Fin 3) (row : Fin 17) (ph : Fin 2) :
    (stateCoefficient method old first last j).coordinate m row ph =
      denseCoefficient method (old.coordinate m row ph) (first.coordinate m row ph)
        (last.coordinate m row ph) j := by
  rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> simp [stateCoefficient]

def Path.coefficient (path : Path) (j : Fin 3) : Wake.SplitState :=
  ⟨stateCoefficient path.wind.method path.old.rational (path.stages 0).rational (path.stages 1).rational j,
   stateCoefficient path.wind.method path.old.inverseRootTwo (path.stages 0).inverseRootTwo
     (path.stages 1).inverseRootTwo j⟩

theorem Path.stored_heightCoefficient (c : Trajectory) (j m : Fin 3) (ph : Fin 2) :
    ((Path.stored c).coefficient j).rational.height m ph = c.heightCoefficient m ph j := by
  simp only [Path.stored, Path.coefficient, stateCoefficient, Path.wind, sourceWindCell,
    denseCoefficient, Trajectory.heightCoefficient, PhysicalCoefficients.amplitude,
    ReconstructionSelectionsContact.weight_same]
  apply Finset.sum_congr rfl
  intro v _
  fin_cases v <;> rfl

theorem Path.stored_inverseRootTwoHeightCoefficient (c : Trajectory) (j m : Fin 3) (ph : Fin 2) :
    ((Path.stored c).coefficient j).inverseRootTwo.height m ph = 0 := by
  change denseCoefficient c.receipt.method 0 0 0 j = 0
  unfold denseCoefficient
  apply Finset.sum_eq_zero
  intro v _
  fin_cases v <;> simp

private theorem denseCoefficient_zero (path : Path) (a b c : ℚ) (j : Fin 3)
    (outside : path.trajectory.temporalDegree < j.val) : denseCoefficient path.wind.method a b c j = 0 := by
  change denseCoefficient path.trajectory.receipt.method a b c j = 0
  cases h : path.trajectory.receipt.method
  · have hj : j = 2 := Fin.ext (by simp [Trajectory.temporalDegree, h] at outside; omega)
    subst j
    rw [denseCoefficient_euler]
    rfl
  · simp [Trajectory.temporalDegree, h, not_lt_of_ge (Nat.le_of_lt_succ j.isLt)] at outside

theorem Path.heightCoefficient_zero (path : Path) (j m : Fin 3) (ph : Fin 2)
    (outside : path.trajectory.temporalDegree < j.val) :
    (path.coefficient j).rational.height m ph = 0 ∧
      (path.coefficient j).inverseRootTwo.height m ph = 0 :=
  ⟨denseCoefficient_zero path _ _ _ j outside, denseCoefficient_zero path _ _ _ j outside⟩

def Path.coefficients (path : Path) (θ : ℝ) (m : Fin 3) : Coefficients :=
  fun row ph => ∑ j, (path.coefficient j).coefficients m row ph * θ ^ j.val

theorem Path.coefficients_limbwise (path : Path) (θ : ℝ) (m : Fin 3) (row : Fin 17) (ph : Fin 2) :
    path.coefficients θ m row ph =
      Trajectory.powerValue θ (fun j => (path.coefficient j).rational.coordinate m row ph) +
      inverseRootTwo * Trajectory.powerValue θ (fun j => (path.coefficient j).inverseRootTwo.coordinate m row ph) := by
  simp only [Path.coefficients, Wake.SplitState.coefficients, carryCoefficients, StageState.coefficients,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Trajectory.powerValue, Finset.mul_sum, ← Finset.sum_add_distrib,
    inverseRootTwo]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem powerValue_zero (method : Method) (a b c : ℚ) :
    Trajectory.powerValue 0 (denseCoefficient method a b c) = (a : ℝ) := by
  cases method <;> simp [Trajectory.powerValue, denseCoefficient_euler, denseCoefficient_radau,
    TemporalTable.radauCoefficients, Fin.sum_univ_three]

private theorem powerValue_stage (method : Method) (a b c : ℚ) (j : Fin 2)
    (active : j.val < stageCount method) :
    Trajectory.powerValue (stageNode method j : ℝ) (denseCoefficient method a b c) =
      ((![(b : ℝ), (c : ℝ)] : Fin 2 → ℝ) j) := by
  cases method with
  | BackwardEuler =>
    have first : j = 0 := Fin.ext (by simp [stageCount] at active; omega)
    subst j
    norm_num [Trajectory.powerValue, denseCoefficient_euler, stageNode, Fin.sum_univ_three,
      Matrix.cons_val_two]
  | RadauIIA =>
    fin_cases j <;> norm_num [Trajectory.powerValue, denseCoefficient_radau,
      TemporalTable.radauCoefficients, stageNode, Fin.sum_univ_three, Matrix.cons_val_two] <;> ring

theorem Path.coefficients_start (path : Path) (m : Fin 3) :
    path.coefficients 0 m = path.old.coefficients m := by
  funext row ph
  rw [path.coefficients_limbwise]
  simp [Path.coefficient, stateCoefficient_coordinate, powerValue_zero, Wake.SplitState.coefficients,
    carryCoefficients, StageState.coefficients, inverseRootTwo]

theorem Path.coefficients_stage (path : Path) (j : Fin 2)
    (active : j.val < stageCount path.wind.method) (m : Fin 3) :
    path.coefficients (stageNode path.wind.method j : ℝ) m = (path.stages j).coefficients m := by
  funext row ph
  rw [path.coefficients_limbwise]
  simp only [Path.coefficient, stateCoefficient_coordinate, powerValue_stage _ _ _ _ j active,
    Wake.SplitState.coefficients, carryCoefficients, StageState.coefficients,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, inverseRootTwo]
  fin_cases j <;> rfl

theorem Path.coefficients_endpoint (path : Path) (m : Fin 3) :
    path.coefficients 1 m = path.endpoint.coefficients m := by
  have active : (lastStage path.wind.method).val < stageCount path.wind.method := by
    cases path.wind.method <;> simp [lastStage, stageCount]
  have finalNode : (stageNode path.wind.method (lastStage path.wind.method) : ℝ) = 1 := by
    cases h : path.wind.method <;> norm_num [h, lastStage, stageNode]
  simpa only [finalNode, Path.endpoint, Wake.endState] using path.coefficients_stage _ active m

def Path.graph (path : Path) (θ : ℝ) : Horizontal → ℝ :=
  Wake.coefficientSurface path.trajectory.parameters (path.coefficients θ)

theorem Path.graph_start (path : Path) : path.graph 0 = Wake.surface path.trajectory.parameters path.old := by
  simp only [Path.graph, Wake.coefficientSurface, Wake.surface, path.coefficients_start]

theorem Path.graph_stage (path : Path) (j : Fin 2) (active : j.val < stageCount path.wind.method) :
    path.graph (Navier.FreeSurfaceResponseSource.Temporal.node path.wind.method j) =
      Wake.surface path.trajectory.parameters (path.stages j) := by
  rw [← stageNode_cast]
  simp only [Path.graph, Wake.coefficientSurface, Wake.surface, path.coefficients_stage j active]

theorem Path.graph_endpoint (path : Path) : path.graph 1 = Wake.surface path.trajectory.parameters path.endpoint := by
  simp only [Path.graph, Wake.coefficientSurface, Wake.surface, path.coefficients_endpoint]

/-- The freshly solved states satisfy the original stage equations. -/
theorem Path.original_rows (path : Path) (fits : path.Forced)
    (domain : Meaning.Domain path.trajectory.receipt) (m : Fin 3) (j : Fin 2) (row : Fin 17) (ph : Fin 2)
    (activeStage : j.val < stageCount path.wind.method) (activeRow : path.wind.ActiveRow row) :
    originalStageRow path.trajectory.receipt domain path.old.coefficients
      (fun k => (path.stages k).coefficients) m j row ph = 0 := by
  rw [← sourceStageRow_denotes]
  exact Wake.Forced.physical_rows fits m j row ph activeStage activeRow

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
