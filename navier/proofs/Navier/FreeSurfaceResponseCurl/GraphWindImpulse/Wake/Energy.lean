import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.State

/-! The fixed-slab mechanical energy of the difference satisfies an exact
account at the solver endpoints. The BE and Radau losses are the temporal
losses of the coupled energy state, including its elevation. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake

open Continuation
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseSource Capture
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

structure Slab where
  parameters : RationalParameters
  order : Projection.Order
  frequency : Fin 3 → Frequency

def slab (c : WindCell) : Slab := ⟨c.parameters, c.order, c.frequency⟩

def Slab.form (s : Slab) (m : Fin 3) (x : SplitState) :
    W s.parameters.parameters.semanticPoint (s.frequency m) :=
  value s.parameters.parameters (s.frequency m) (s.order .poloidal) (s.order .transverse)
    (x.coefficients m)

def Slab.state (s : Slab) (m : Fin 3) (x : SplitState) :
    X s.parameters.parameters.semanticPoint (s.frequency m) :=
  stateInclusion s.parameters.parameters.semanticPoint (s.frequency m) (s.form m x)

def Slab.energy (s : Slab) (x : SplitState) : ℝ :=
  ∑ m, FreeSurfaceResponse.Temporal.energy (s.state m x)

def endState (c : WindCell) (stages : SplitStages) : SplitState := stages (lastStage c.method)

def modeLoss (c : WindCell) (old : SplitState) (stages : SplitStages) (m : Fin 3) : ℝ :=
  let s := slab c
  match c.method with
  | .BackwardEuler => FreeSurfaceResponse.Temporal.energy (s.state m (stages 0) - s.state m old)
  | .RadauIIA => FreeSurfaceResponse.Temporal.radauLoss (s.state m old) (fun j => s.state m (stages j))

def modeDissipation (c : WindCell) (stages : SplitStages) (m : Fin 3) : ℝ :=
  let d := fun j => ‖formVelocity c.parameters.parameters.semanticPoint (c.frequency m)
    ((slab c).form m (stages j))‖ ^ 2
  match c.method with
  | .BackwardEuler => d 0
  | .RadauIIA => FreeSurfaceResponse.Temporal.weighted d

def temporalLoss (c : WindCell) (old : SplitState) (stages : SplitStages) : ℝ :=
  ∑ m, modeLoss c old stages m

def dissipation (c : WindCell) (stages : SplitStages) : ℝ :=
  (c.duration : ℝ) * ∑ m, modeDissipation c stages m

private theorem active_zero (c : WindCell) (row : Fin 17) (h : ¬ c.ActiveRow row) :
    active (c.order .poloidal) (c.order .transverse) row = 0 := by
  unfold WindCell.ActiveRow active at *
  split_ifs at * <;> simp_all

private theorem residual_action_zero (c : WindCell) (old : SplitState) (stages : SplitStages)
    (fits : Homogeneous c old stages) (m : Fin 3) (j : Fin 2) (hj : j.val < stageCount c.method) :
    let p := c.parameters.parameters
    let k := c.frequency m
    let chart := value p k (c.order .poloidal) (c.order .transverse)
    fullResidual p.semanticPoint k (stateInclusion p.semanticPoint k
      (chart (Temporal.rate c.method (c.duration : ℝ) (old.coefficients m)
        (fun i => (stages i).coefficients m) j))) ((slab c).form m (stages j)) 0
      ((slab c).form m (stages j)) = 0 := by
  have row (r : Fin 17) (ph : Fin 2) (hr : c.ActiveRow r) :=
    Forced.physical_rows fits m j r ph hj hr
  simp only [WindCell.physicalStageRow, WindCell.physicalRow, WindCell.zeroLoad_load,
    physical_zero_load] at row
  dsimp only [WindCell.zeroLoad] at row
  dsimp only [Slab.form, slab]
  rw [residual_work]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ph _ => ?_
  by_cases hr : c.ActiveRow r
  · exact mul_eq_zero_of_right _ (row r ph hr)
  · rw [active_zero c r hr, zero_mul, zero_mul]

theorem mode_account (c : WindCell) (old : SplitState) (stages : SplitStages)
    (fits : Homogeneous c old stages) (nonzero : (c.duration : ℝ) ≠ 0) (m : Fin 3) :
    let s := slab c
    FreeSurfaceResponse.Temporal.energy (s.state m (endState c stages)) -
      FreeSurfaceResponse.Temporal.energy (s.state m old) + modeLoss c old stages m +
      (c.duration : ℝ) * modeDissipation c stages m = 0 := by
  cases method_eq : c.method with
  | BackwardEuler =>
    have zero := residual_action_zero c old stages fits m 0 (by simp [stageCount, method_eq])
    simp only [Temporal.rate, method_eq] at zero
    have balance := Reconstruction.euler_account c.parameters.parameters (c.frequency m)
      (c.order .poloidal) (c.order .transverse) (c.duration : ℝ) nonzero (old.coefficients m)
      ((stages 0).coefficients m) 0
    dsimp only at balance
    dsimp only [Slab.form, slab] at zero
    rw [← euler_rate_reconstruction, ← residual_work, zero] at balance
    simp only [zero_apply, mul_zero, add_zero] at balance
    simp only [endState, method_eq, lastStage, modeLoss, modeDissipation,
      Slab.state, Slab.form, slab, FreeSurfaceResponse.Temporal.energy]
    exact balance
  | RadauIIA =>
    have zero (j : Fin 2) := residual_action_zero c old stages fits m j (by simpa [stageCount, method_eq] using j.isLt)
    simp only [Temporal.rate, method_eq] at zero
    have balance := Reconstruction.radau_account c.parameters.parameters (c.frequency m)
      (c.order .poloidal) (c.order .transverse) (c.duration : ℝ) nonzero (old.coefficients m)
      (fun j => (stages j).coefficients m) (fun _ => 0)
    dsimp only at balance
    dsimp only [Slab.form, slab] at zero
    simp_rw [← radau_rate_reconstruction, ← residual_work, zero] at balance
    simp only [FreeSurfaceResponse.Temporal.weighted, zero_apply, mul_zero, add_zero] at balance
    simp only [endState, method_eq, lastStage, modeLoss, modeDissipation,
      Slab.state, Slab.form, slab, FreeSurfaceResponse.Temporal.weighted]
    exact balance

theorem energy_account (c : WindCell) (old : SplitState) (stages : SplitStages)
    (fits : Homogeneous c old stages) (nonzero : (c.duration : ℝ) ≠ 0) :
    (slab c).energy (endState c stages) + temporalLoss c old stages + dissipation c stages =
      (slab c).energy old := by
  have total := Finset.sum_eq_zero (fun m (_ : m ∈ (Finset.univ : Finset (Fin 3))) =>
    mode_account c old stages fits nonzero m)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at total
  unfold Slab.energy temporalLoss dissipation
  linarith only [total]

theorem energy_nonneg (s : Slab) (x : SplitState) : 0 ≤ s.energy x := by
  unfold Slab.energy FreeSurfaceResponse.Temporal.energy
  positivity

theorem temporalLoss_nonneg (c : WindCell) (old : SplitState) (stages : SplitStages) :
    0 ≤ temporalLoss c old stages := by
  refine Finset.sum_nonneg fun m _ => ?_
  unfold modeLoss
  cases c.method
  · unfold FreeSurfaceResponse.Temporal.energy
    positivity
  · exact FreeSurfaceResponse.Temporal.radauLoss_nonnegative _ _

theorem dissipation_nonneg (c : WindCell) (stages : SplitStages) (time : 0 ≤ (c.duration : ℝ)) :
    0 ≤ dissipation c stages := by
  refine mul_nonneg time (Finset.sum_nonneg fun m _ => ?_)
  unfold modeDissipation
  cases c.method <;> dsimp only [FreeSurfaceResponse.Temporal.weighted] <;> positivity

theorem energy_nonincrease (c : WindCell) (old : SplitState) (stages : SplitStages)
    (fits : Homogeneous c old stages) (time : 0 < (c.duration : ℝ)) :
    (slab c).energy (endState c stages) ≤ (slab c).energy old := by
  linarith only [energy_account c old stages fits time.ne', temporalLoss_nonneg c old stages,
    dissipation_nonneg c stages time.le]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake
