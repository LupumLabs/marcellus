import Navier.Semantics.FreeSurfaceModalCandidateLift
import Navier.Semantics.FreeSurfaceModeWeakEnergy

/-! The actual target-mode momentum residual and physical kinematic discrepancy. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateResidual

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePolynomial
  FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceModeTraction FreeSurfaceModalCandidateLift FreeSurfaceSourceCell FreeSurfaceSourceDual
open FreeSurfaceSourceCharges (heightRate kinematicDiscrepancy)
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

def restoringGap (p : Point) (k : Frequency) : ℝ :=
  restoringWeight p k - FreeSurfacePhysical.kappa p.1

theorem restoringGap_eq (p : Point) (k : Frequency) :
    restoringGap p k = p.1.surfaceTension * (waveSquare k - 1) := by
  rw [restoringGap, restoringWeight, waveNumber_sq, FreeSurfacePhysical.kappa]
  ring

def targetQ (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency)
    (start t : ℝ) : PhaseVector :=
  forcing r start t - restoringWeight (actualPositivePoint r parameters) k • height r start t

theorem targetQ_primary_difference (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    targetQ r parameters k start t = q r start t -
      restoringGap (actualPositivePoint r parameters) k • height r start t := by
  dsimp [targetQ, q, restoringGap, actualPositivePoint, actualPhysicalPoint,
    FreeSurfaceHilbert.toPositivePoint]
  module

def massDual (p : Point) (k : Frequency) (u : H p k) : StrongDual ℝ (V p k) :=
  (innerSL ℝ u).comp (inclusion p k)

theorem massDual_apply (p : Point) (k : Frequency) (u : H p k) (v : V p k) :
    massDual p k u v = inner ℝ u (inclusion p k v) := rfl

def residual (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency)
    (start t : ℝ) : StrongDual ℝ (V (actualPositivePoint r parameters) k) :=
  normalLoad _ k (targetQ r parameters k start t) -
    innerSL ℝ (chartLift _ k r.chart (q r start t)) -
      massDual _ k (inclusion _ k (chartLift _ k r.chart (qDot r)))

theorem residual_apply (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency)
    (start t : ℝ) (v : V (actualPositivePoint r parameters) k) :
    residual r parameters k start t v =
      inner ℝ (targetQ r parameters k start t) (normalTrace _ k (inclusion _ k v)) -
        inner ℝ (chartLift _ k r.chart (q r start t)) v -
          inner ℝ (inclusion _ k (chartLift _ k r.chart (qDot r))) (inclusion _ k v) := rfl

theorem kinematic_defect (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    heightRate r - normalTrace _ k (velocity _ k (candidateState r parameters k start t)) =
      kinematicDiscrepancy r start t := by
  rw [candidateState_encode, encodeState_velocity, chartLift_normalTrace]
  rfl

theorem reconstruction_balance (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ) :
    FreeSurfaceModeWeakEnergy.formPivot _ k (candidateRate r parameters k) +
      coupledForm _ k (candidateForm r parameters k start t) =
        momentumInsert _ k (normalLoad _ k (forcing r start t) - residual r parameters k start t) +
          pivot _ k (physicalKinematicInsert _ k (kinematicDiscrepancy r start t)) := by
  let p := actualPositivePoint r parameters
  ext w
  simp only [add_apply, FreeSurfaceModeWeakEnergy.formPivot_apply, coupledForm_apply,
    momentumInsert_apply, sub_apply, pivot_apply, candidateRate, candidateForm,
    stateInclusion_encodeForm, stateInclusion_velocity, stateInclusion_heightEnergy,
    encodeState_velocity, encodeState_heightEnergy,
    encodeForm_velocity, encodeForm_heightEnergy, residual_apply, normalLoad_apply,
    normalVelocityTrace, ContinuousLinearMap.comp_apply, physicalKinematicInsert_apply,
    energyNormalTrace_apply, chartLift_normalTrace, real_inner_smul_left, inner_smul_right,
    state_inner, inner_zero_left]
  simp only [targetQ, kinematicDiscrepancy, inner_sub_left, real_inner_smul_left]
  ring_nf
  rw [heightScale_sq]
  ring

theorem targetQ_continuous (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    Continuous (targetQ r parameters k start) :=
  (affine_continuous _ _ _).sub ((affine_continuous _ _ _).const_smul _)

theorem residual_continuous (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    Continuous (residual r parameters k start) := by
  apply Continuous.sub
  · exact ((normalLoad _ k).continuous.comp (targetQ_continuous r parameters k start)).sub
      ((innerSL ℝ).continuous.comp ((chartLift _ k r.chart).continuous.comp (by
        change Continuous (fun t => forcing r start t -
          FreeSurfacePhysical.kappa (physicalParameters r.parameters) • height r start t)
        exact (affine_continuous _ _ _).sub ((affine_continuous _ _ _).const_smul _))))
  · exact continuous_const

theorem stationary_residual (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start t : ℝ)
    (zeroQ : q r start t = 0) (zeroRate : qDot r = 0) :
    residual r parameters k start t =
      -(restoringGap (actualPositivePoint r parameters) k • normalLoad _ k (height r start t)) := by
  rw [residual, targetQ_primary_difference, zeroQ, zeroRate, map_zero, map_zero]
  simp [massDual]

end
end Navier.Semantics.FreeSurfaceModalCandidateResidual
