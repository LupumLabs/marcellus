import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Energy

/-! Physical stage rows and endpoint contraction for arbitrary real coefficients. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseSource Capture
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev RealState := Fin 3 → Coefficients
abbrev RealStages := Fin 2 → RealState

def realForm (s : Wake.Slab) (m : Fin 3) (x : RealState) :
    W s.parameters.parameters.semanticPoint (s.frequency m) :=
  value s.parameters.parameters (s.frequency m) (s.order .poloidal) (s.order .transverse) (x m)

def realState (s : Wake.Slab) (m : Fin 3) (x : RealState) :
    X s.parameters.parameters.semanticPoint (s.frequency m) :=
  stateInclusion s.parameters.parameters.semanticPoint (s.frequency m) (realForm s m x)

def realEnergy (s : Wake.Slab) (x : RealState) : ℝ :=
  ∑ m, FreeSurfaceResponse.Temporal.energy (realState s m x)

theorem realEnergy_split (s : Wake.Slab) (x : Wake.SplitState) :
    realEnergy s x.coefficients = s.energy x := rfl

theorem realEnergy_nonneg (s : Wake.Slab) (x : RealState) : 0 ≤ realEnergy s x := by
  unfold realEnergy FreeSurfaceResponse.Temporal.energy
  exact Finset.sum_nonneg fun _ _ => by positivity

def realEndState (c : WindCell) (stages : RealStages) : RealState := stages (lastStage c.method)

def RealForced (c : WindCell) (old : RealState) (stages : RealStages) : Prop :=
  ∀ (m : Fin 3) (j : Fin 2) (r : Fin 17) (ph : Fin 2),
    j.val < stageCount c.method → c.ActiveRow r → c.physicalStageRow old stages m j r ph = 0

def RealHomogeneous (c : WindCell) (old : RealState) (stages : RealStages) : Prop :=
  RealForced c.zeroLoad old stages

theorem realForced_of_split {c : WindCell} {old : Wake.SplitState} {stages : Wake.SplitStages}
    (fits : Wake.Forced c old stages) :
    RealForced c old.coefficients (fun j => (stages j).coefficients) :=
  fits.physical_rows

theorem realHomogeneous_of_split {c : WindCell} {old : Wake.SplitState} {stages : Wake.SplitStages}
    (fits : Wake.Homogeneous c old stages) :
    RealHomogeneous c old.coefficients (fun j => (stages j).coefficients) :=
  realForced_of_split fits

private theorem rate_sub (method : Method) (dt : ℝ) (a b : Coefficients)
    (x y : Fin 2 → Coefficients) (j : Fin 2) :
    Temporal.rate method dt (a - b) (fun i => x i - y i) j =
      Temporal.rate method dt a x j - Temporal.rate method dt b y j := by
  cases method with
  | BackwardEuler =>
    simp only [Temporal.rate, eulerRate]
    module
  | RadauIIA =>
    fin_cases j <;> norm_num [Temporal.rate, radauRate, radauNumerator] <;> module

theorem physicalStageRow_sub (c : WindCell) (a b : RealState) (x y : RealStages)
    (m : Fin 3) (j : Fin 2) (r : Fin 17) (ph : Fin 2) :
    c.zeroLoad.physicalStageRow (a - b) (fun i => x i - y i) m j r ph =
      c.physicalStageRow a x m j r ph - c.physicalStageRow b y m j r ph := by
  unfold WindCell.physicalStageRow
  rw [WindCell.zeroLoad_load]
  unfold WindCell.physicalRow
  dsimp only [WindCell.zeroLoad]
  simp only [physical_zero_load, Pi.sub_apply, rate_sub, value_sub, fullResidual, map_sub,
    sub_apply, add_apply, ContinuousLinearMap.comp_apply, zero_apply, sub_zero]
  ring

/-- The affine Cartesian load cancels from the difference of any two real
solutions on the same original cell. -/
theorem real_forced_sub {c : WindCell} {a b : RealState} {x y : RealStages}
    (hx : RealForced c a x) (hy : RealForced c b y) :
    RealHomogeneous c (a - b) (fun j => x j - y j) := by
  intro m j r ph time row
  rw [physicalStageRow_sub, hx m j r ph time row, hy m j r ph time row, sub_zero]

theorem real_homogeneous_sub {c : WindCell} {a b : RealState} {x y : RealStages}
    (hx : RealHomogeneous c a x) (hy : RealHomogeneous c b y) :
    RealHomogeneous c (a - b) (fun j => x j - y j) :=
  real_forced_sub (c := c.zeroLoad) hx hy

theorem real_homogeneous_add_to_forced {c : WindCell} {a b : RealState} {x y : RealStages}
    (hx : RealForced c a x) (hy : RealHomogeneous c b y) :
    RealForced c (a + b) (fun j => x j + y j) := by
  intro m j r ph time row
  have cancel := physicalStageRow_sub c (a + b) a (fun i => x i + y i) x m j r ph
  simp only [add_sub_cancel_left] at cancel
  rw [hy m j r ph time row, hx m j r ph time row, sub_zero] at cancel
  exact cancel.symm

private theorem residual_action_zero (c : WindCell) (old : RealState) (stages : RealStages)
    (fits : RealHomogeneous c old stages) (m : Fin 3) (j : Fin 2) (hj : j.val < stageCount c.method) :
    let p := c.parameters.parameters
    let k := c.frequency m
    let chart := value p k (c.order .poloidal) (c.order .transverse)
    fullResidual p.semanticPoint k (stateInclusion p.semanticPoint k
      (chart (Temporal.rate c.method (c.duration : ℝ) (old m) (fun i => stages i m) j)))
      (realForm (Wake.slab c) m (stages j)) 0 (realForm (Wake.slab c) m (stages j)) = 0 := by
  have row (r : Fin 17) (ph : Fin 2) (hr : c.ActiveRow r) := fits m j r ph hj hr
  simp only [WindCell.physicalStageRow, WindCell.physicalRow, WindCell.zeroLoad_load,
    physical_zero_load] at row
  dsimp only [WindCell.zeroLoad] at row
  dsimp only [realForm, Wake.slab]
  rw [residual_work]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ph _ => ?_
  by_cases hr : c.ActiveRow r
  · exact mul_eq_zero_of_right _ (row r ph hr)
  · have inactive : active (c.order .poloidal) (c.order .transverse) r = 0 := by
      unfold WindCell.ActiveRow active at *
      split_ifs at * <;> simp_all
    rw [inactive, zero_mul, zero_mul]

def realModeLoss (c : WindCell) (old : RealState) (stages : RealStages) (m : Fin 3) : ℝ :=
  let s := Wake.slab c
  match c.method with
  | .BackwardEuler => FreeSurfaceResponse.Temporal.energy (realState s m (stages 0) - realState s m old)
  | .RadauIIA => FreeSurfaceResponse.Temporal.radauLoss (realState s m old) (fun j => realState s m (stages j))

def realModeDissipation (c : WindCell) (stages : RealStages) (m : Fin 3) : ℝ :=
  let d := fun j => ‖formVelocity c.parameters.parameters.semanticPoint (c.frequency m)
    (realForm (Wake.slab c) m (stages j))‖ ^ 2
  match c.method with
  | .BackwardEuler => d 0
  | .RadauIIA => FreeSurfaceResponse.Temporal.weighted d

theorem realModeLoss_nonneg (c : WindCell) (old : RealState) (stages : RealStages) (m : Fin 3) :
    0 ≤ realModeLoss c old stages m := by
  unfold realModeLoss
  cases c.method
  · unfold FreeSurfaceResponse.Temporal.energy
    positivity
  · exact FreeSurfaceResponse.Temporal.radauLoss_nonnegative _ _

theorem realModeDissipation_nonneg (c : WindCell) (stages : RealStages) (m : Fin 3) :
    0 ≤ realModeDissipation c stages m := by
  unfold realModeDissipation
  cases c.method <;> dsimp only [FreeSurfaceResponse.Temporal.weighted] <;> positivity

/-- Testing by each actual stage turns the zero physical rows into the
Backward Euler or Radau IIA energy balance on the reference slab. -/
theorem realMode_account (c : WindCell) (old : RealState) (stages : RealStages)
    (fits : RealHomogeneous c old stages) (nonzero : (c.duration : ℝ) ≠ 0) (m : Fin 3) :
    let s := Wake.slab c
    FreeSurfaceResponse.Temporal.energy (realState s m (realEndState c stages)) -
      FreeSurfaceResponse.Temporal.energy (realState s m old) + realModeLoss c old stages m +
      (c.duration : ℝ) * realModeDissipation c stages m = 0 := by
  cases method_eq : c.method with
  | BackwardEuler =>
    have zero := residual_action_zero c old stages fits m 0 (by simp [stageCount, method_eq])
    simp only [realForm, Wake.slab, Temporal.rate, method_eq] at zero
    have balance := Reconstruction.euler_account c.parameters.parameters (c.frequency m)
      (c.order .poloidal) (c.order .transverse) (c.duration : ℝ) nonzero (old m) (stages 0 m) 0
    dsimp only at balance
    rw [← euler_rate_reconstruction, ← residual_work, zero] at balance
    simp only [zero_apply, mul_zero, add_zero] at balance
    simp only [realEndState, method_eq, lastStage, realModeLoss, realModeDissipation,
      realState, realForm, Wake.slab, FreeSurfaceResponse.Temporal.energy]
    exact balance
  | RadauIIA =>
    have zero (j : Fin 2) := residual_action_zero c old stages fits m j (by simpa [stageCount, method_eq] using j.isLt)
    simp only [realForm, Wake.slab, Temporal.rate, method_eq] at zero
    have balance := Reconstruction.radau_account c.parameters.parameters (c.frequency m)
      (c.order .poloidal) (c.order .transverse) (c.duration : ℝ) nonzero (old m) (fun j => stages j m)
      (fun _ => 0)
    dsimp only at balance
    simp_rw [← radau_rate_reconstruction, ← residual_work, zero] at balance
    simp only [FreeSurfaceResponse.Temporal.weighted, zero_apply, mul_zero, add_zero] at balance
    simp only [realEndState, method_eq, lastStage, realModeLoss, realModeDissipation,
      realState, realForm, Wake.slab, FreeSurfaceResponse.Temporal.weighted]
    exact balance

theorem realEnergy_nonincrease (c : WindCell) (old : RealState) (stages : RealStages)
    (fits : RealHomogeneous c old stages) (time : 0 < (c.duration : ℝ)) :
    realEnergy (Wake.slab c) (realEndState c stages) ≤ realEnergy (Wake.slab c) old := by
  unfold realEnergy
  refine Finset.sum_le_sum fun m _ => ?_
  have work := mul_nonneg time.le (realModeDissipation_nonneg c stages m)
  linarith only [realMode_account c old stages fits time.ne' m, realModeLoss_nonneg c old stages m, work]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
