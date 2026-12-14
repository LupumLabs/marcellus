import Navier.FreeSurfaceResponseCurl.Continuation.WindMatrices

/-! Rational residuals of each active BE or Radau momentum and kinematic row. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseSource Capture
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.Semantics FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def stageRateQ (method : Method) (dt old first last : ℚ) (stage : Fin 2) : ℚ :=
  match method with
  | .BackwardEuler => (first - old) / dt
  | .RadauIIA =>
    if stage = 0 then (3 * first + last - 4 * old) / (2 * dt)
    else (-9 * first + 5 * last + 4 * old) / (2 * dt)

/-- The independent residual traversal differentiates the doubled Lagrange
weights at the original nodes before dividing by twice the original duration. -/
def interpolationRateQ (method : Method) (dt old first last : ℚ) (j : Fin 2) : ℚ :=
  let θ := stageNode method j
  match method with
  | .BackwardEuler => (-2 * old + 2 * first) / (2 * dt)
  | .RadauIIA => ((12 * θ - 8) * old + (9 - 18 * θ) * first + (6 * θ - 1) * last) / (2 * dt)

theorem interpolationRate_eq (method : Method) (dt old first last : ℚ) (j : Fin 2) :
    interpolationRateQ method dt old first last j = stageRateQ method dt old first last j := by
  cases method <;> fin_cases j <;>
    norm_num [interpolationRateQ, stageRateQ, stageNode, div_eq_mul_inv] <;> ring_nf <;> simp

def stageRate (method : Method) (dt : ℚ) (old : StageState) (stages : Stages) (stage : Fin 2) : StageState :=
  ⟨fun s m ph i => stageRateQ method dt (old.velocity s m ph i)
      ((stages 0).velocity s m ph i) ((stages 1).velocity s m ph i) stage,
   fun m ph => stageRateQ method dt (old.height m ph) ((stages 0).height m ph) ((stages 1).height m ph) stage⟩

theorem stageRate_coordinate (method : Method) (dt : ℚ) (old : StageState) (stages : Stages)
    (stage : Fin 2) (m : Fin 3) (row : Fin 17) (ph : Fin 2) :
    (stageRate method dt old stages stage).coordinate m row ph =
      stageRateQ method dt (old.coordinate m row ph) ((stages 0).coordinate m row ph)
        ((stages 1).coordinate m row ph) stage := by
  unfold StageState.coordinate
  split_ifs <;> rfl

theorem stageRate_cast (method : Method) (dt : ℚ) (old : StageState) (stages : Stages)
    (stage : Fin 2) (m : Fin 3) :
    (stageRate method dt old stages stage).coefficients m =
      Temporal.rate method (dt : ℝ) (old.coefficients m) (fun j => (stages j).coefficients m) stage := by
  funext row ph
  simp only [StageState.coefficients, stageRate_coordinate]
  cases method with
  | BackwardEuler => simp [stageRateQ, Temporal.rate, eulerRate, div_eq_inv_mul, StageState.coefficients]
  | RadauIIA =>
    fin_cases stage <;> simp [stageRateQ, Temporal.rate, radauRate, radauNumerator, div_eq_inv_mul,
      StageState.coefficients]

structure WindCell where
  parameters : RationalParameters
  order : Projection.Order
  frequency : Fin 3 → Frequency
  duration : ℚ
  method : Method
  startLoad : Fin 3 → TractionQ
  endLoad : Fin 3 → TractionQ

def WindCell.load (c : WindCell) (m : Fin 3) (stage : Fin 2) : TractionQ :=
  (c.startLoad m).affine (c.endLoad m) (stageNode c.method stage)

def WindCell.zeroLoad (c : WindCell) : WindCell :=
  { c with startLoad := fun _ => TractionQ.zero, endLoad := fun _ => TractionQ.zero }

@[simp] theorem WindCell.zeroLoad_load (c : WindCell) (m : Fin 3) (stage : Fin 2) :
    c.zeroLoad.load m stage = TractionQ.zero := by
  apply TractionQ.ext
  · funext ph
    simp [WindCell.zeroLoad, WindCell.load, TractionQ.affine, TractionQ.zero]
  · funext ax ph
    simp [WindCell.zeroLoad, WindCell.load, TractionQ.affine, TractionQ.zero]

def massQ (p : RationalParameters) (k : Frequency) (trial test : Fin 17) : ℚ :=
  match rowKind trial, rowKind test with
  | .poloidal j, .poloidal i => poloidalMassQ p k j i
  | .transverse j, .transverse i => transverseMassQ p k j i
  | .height, .height => 1
  | _, _ => 0

def spatialQ (p : RationalParameters) (k : Frequency) (trial test : Fin 17) : ℚ :=
  match rowKind trial, rowKind test with
  | .poloidal j, .poloidal i => poloidalStrainQ p k j i
  | .transverse j, .transverse i => transverseStrainQ p k j i
  | .height, .poloidal i => p.restoring k * poloidalTop i
  | .poloidal j, .height => -poloidalTop j
  | _, _ => 0

def forceQ (p : RationalParameters) (k : Frequency) (load : TractionQ) (test : Fin 17) (ph : Fin 2) : ℚ :=
  match rowKind test with
  | .poloidal i => poloidalForceQ p k load i ph
  | .transverse i => transverseForceQ p k load i ph
  | .height => 0

def activeQ (order : Projection.Order) (row : Fin 17) : ℚ :=
  match rowKind row with
  | .poloidal i => if i.val < order .poloidal then 1 else 0
  | .transverse i => if i.val < order .transverse then 1 else 0
  | .height => 1

theorem activeQ_cast (order : Projection.Order) (row : Fin 17) :
    (activeQ order row : ℝ) = active (order .poloidal) (order .transverse) row := by
  rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · rw [activeQ, rowKind_poloidal]
    by_cases h : i.val < order .poloidal <;> simp [active, poloidalRow, i.isLt, h]
  · rw [activeQ, rowKind_transverse]
    by_cases h : i.val < order .transverse <;>
      simp [active, transverseRow, h, show ¬ 8 + i.val < 8 by omega,
        show 8 + i.val < 16 by omega]
  · rw [activeQ, rowKind_height]
    norm_num [active, heightRow]

def WindCell.rowResidual (c : WindCell) (load : TractionQ) (rate state : StageState)
    (mode : Fin 3) (row : Fin 17) (ph : Fin 2) : ℚ :=
  let p := c.parameters
  let k := c.frequency mode
  (∑ j : Fin 17, activeQ c.order j *
    (massQ p k j row * rate.coordinate mode j ph + spatialQ p k j row * state.coordinate mode j ph)) -
    forceQ p k load row ph

def WindCell.ActiveRow (c : WindCell) (row : Fin 17) : Prop :=
  active (c.order .poloidal) (c.order .transverse) row = 1

/-! The native verifier checks these equalities in both rational components. -/
def WindCell.Fits (c : WindCell) (old : StageState) (stages : Stages) : Prop :=
  ∀ (mode : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2),
    stage.val < stageCount c.method → c.ActiveRow row →
    c.rowResidual (c.load mode stage) (stageRate c.method c.duration old stages stage) (stages stage)
      mode row ph = 0

end
end Navier.FreeSurfaceResponseCurl.Continuation
