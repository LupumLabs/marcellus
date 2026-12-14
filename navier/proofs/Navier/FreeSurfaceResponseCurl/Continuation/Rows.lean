import Navier.FreeSurfaceResponseCurl.Continuation.RowsBasis

/-! Exact row evaluation and superposition for one prescribed cell. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseSource Capture
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- Evaluate a physical row from its exact rational modal entries. -/
theorem evaluate_matrix (p : Parameters) (k : Frequency) (order : Projection.Order)
    (L : W p.semanticPoint k →L[ℝ] StrongDual ℝ (W p.semanticPoint k))
    (entries : Fin 17 → Fin 17 → ℚ)
    (onBasis : ∀ (j row : Fin 17) (a ph : Fin 2),
      L (basisForm p k j a) (basisForm p k row ph) =
        if a = ph then rowScale p k row * (entries j row : ℝ) else 0)
    (x : Coefficients) (row : Fin 17) (ph : Fin 2) :
    L (value p k (order .poloidal) (order .transverse) x) (basisForm p k row ph) =
      rowScale p k row * ∑ j : Fin 17, (activeQ order j : ℝ) * ((entries j row : ℝ) * x j ph) := by
  simp only [value, map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single ph]
  · rw [onBasis, if_pos rfl, activeQ_cast]
    ring
  · intro a _ different
    rw [onBasis, if_neg different, mul_zero]
  · simp

def WindCell.physicalRow (c : WindCell) (load : TractionQ) (rate state : Coefficients)
    (m : Fin 3) (row : Fin 17) (ph : Fin 2) : ℝ :=
  let p := c.parameters.parameters
  let k := c.frequency m
  let reconstruct := value p k (c.order .poloidal) (c.order .transverse)
  fullResidual p.semanticPoint k (stateInclusion p.semanticPoint k (reconstruct rate))
    (reconstruct state) (OriginalLoad.physical p k load.realLoad) (basisForm p k row ph)

theorem WindCell.rowResidual_denotes (c : WindCell) (load : TractionQ) (rate state : StageState)
    (m : Fin 3) (row : Fin 17) (ph : Fin 2) :
    c.physicalRow load (rate.coefficients m) (state.coefficients m) m row ph =
      rowScale c.parameters.parameters (c.frequency m) row * (c.rowResidual load rate state m row ph : ℝ) := by
  let p := c.parameters.parameters
  let k := c.frequency m
  let M := (pivot p.semanticPoint k).comp (stateInclusion p.semanticPoint k)
  have mass := evaluate_matrix p k c.order M (massQ c.parameters k)
    (nativeMass_basis c.parameters k) (rate.coefficients m) row ph
  have spatial := evaluate_matrix p k c.order (coupledForm p.semanticPoint k) (spatialQ c.parameters k)
    (nativeSpatial_basis c.parameters k) (state.coefficients m) row ph
  unfold WindCell.physicalRow fullResidual
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]
  simp only [M, ContinuousLinearMap.comp_apply] at mass
  rw [mass, spatial, nativeForce_basis]
  simp only [WindCell.rowResidual, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_add,
    StageState.coefficients, left_distrib, Finset.sum_add_distrib]
  ring

def WindCell.physicalStageRow (c : WindCell) (old : Fin 3 → Coefficients)
    (stages : Fin 2 → Fin 3 → Coefficients) (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2) : ℝ :=
  c.physicalRow (c.load m stage)
    (Temporal.rate c.method (c.duration : ℝ) (old m) (fun j => stages j m) stage) (stages stage m) m row ph

theorem WindCell.fitted_physical_rows (c : WindCell) (old : StageState) (stages : Stages)
    (fitted : c.Fits old stages) (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2)
    (activeStage : stage.val < stageCount c.method) (activeRow : c.ActiveRow row) :
    c.physicalStageRow old.coefficients (fun j => (stages j).coefficients) m stage row ph = 0 := by
  rw [WindCell.physicalStageRow, ← stageRate_cast, c.rowResidual_denotes, fitted m stage row ph activeStage activeRow]
  simp

private theorem rate_add_scaled (method : Method) (dt t : ℝ) (old delta : Coefficients)
    (stages perturbation : Fin 2 → Coefficients) (j : Fin 2) :
    Temporal.rate method dt (old + t • delta) (fun i => stages i + t • perturbation i) j =
      Temporal.rate method dt old stages j + t • Temporal.rate method dt delta perturbation j := by
  cases method with
  | BackwardEuler =>
    simp only [Temporal.rate, eulerRate]
    module
  | RadauIIA =>
    fin_cases j <;> norm_num [Temporal.rate, radauRate, radauNumerator] <;> module

private theorem zero_load_form (p : Parameters) (k : Frequency) :
    (OriginalLoad.physical p k TractionQ.zero.realLoad).comp (formVelocity p.semanticPoint k) = 0 := by
  ext w
  simp [physical_zero_load]

theorem WindCell.superposition (c : WindCell) (base delta : StageState) (pair : StagePair)
    (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2) :
    c.physicalStageRow (carryCoefficients base delta)
        (fun j => carryCoefficients (pair.reset j) (pair.radical j)) m stage row ph =
      c.physicalStageRow base.coefficients (fun j => (pair.reset j).coefficients) m stage row ph +
      (Real.sqrt 2)⁻¹ *
        c.zeroLoad.physicalStageRow delta.coefficients (fun j => (pair.radical j).coefficients) m stage row ph := by
  simp only [WindCell.physicalStageRow, carryCoefficients, rate_add_scaled, WindCell.zeroLoad_load]
  unfold WindCell.physicalRow fullResidual
  dsimp only [WindCell.zeroLoad]
  simp only [value_add, value_smul, map_add, map_smul, zero_load_form, sub_zero,
    sub_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  ring

theorem WindCell.fitted_carried_rows (c : WindCell) (base delta : StageState) (pair : StagePair)
    (resetFits : c.Fits base pair.reset) (radicalFits : c.zeroLoad.Fits delta pair.radical)
    (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2)
    (activeStage : stage.val < stageCount c.method) (activeRow : c.ActiveRow row) :
    c.physicalStageRow (carryCoefficients base delta)
      (fun j => carryCoefficients (pair.reset j) (pair.radical j)) m stage row ph = 0 := by
  rw [c.superposition base delta pair, c.fitted_physical_rows _ _ resetFits m stage row ph activeStage activeRow,
    c.zeroLoad.fitted_physical_rows _ _ radicalFits m stage row ph activeStage activeRow]
  ring

end
end Navier.FreeSurfaceResponseCurl.Continuation
