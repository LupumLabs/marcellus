import Navier.FreeSurfaceResponseResidualSource.PhysicalPath
import Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum

/-! Same-load weak references compared to the original source path. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison

open Set Filter MeasureTheory Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModalCandidateStability
open Navier.FreeSurfaceResponse ResidualMoments
open TraversalContext ChargeWitness PhysicalChargeLedgerPhase PhysicalPath CompletedComponentMomentum
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

theorem physicalResidual_split (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 2 → Profile) (heightRate eta : PhaseVector)
    (load : OriginalLoad.Load) :
    ResidualCharge.physicalResidual p k w potential rate potentialRate heightRate eta load =
      momentumInsert p.semanticPoint k (physicalMomentum p k w potential rate potentialRate heightRate eta load) +
        pivot p.semanticPoint k (physicalKinematicInsert p.semanticPoint k (ResidualPath.kinematic w heightRate)) := by
  ext test
  rw [← encodeForm_decode p.semanticPoint k test]
  simp only [ResidualCharge.physicalResidual, residual_split, add_apply,
    momentumInsert_apply, encodeForm_velocity, physicalMomentum_apply, pivot_apply,
    physicalKinematicInsert_apply, stateInclusion_encodeForm, encodeState_inner, inner_zero_left,
    zero_add, ResidualPath.kinematic_representation]

def nativeLoad {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    StrongDual ℝ (V (originalParameters setup).semanticPoint (responseBand.frequency mode)) :=
  path (fun power => OriginalLoad.physical (originalParameters setup) (responseBand.frequency mode)
    (PhysicalLoad.coefficient receipt mode power)) (time / originalDuration receipt)

def nativeMomentumDefect {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    StrongDual ℝ (V (originalParameters setup).semanticPoint (responseBand.frequency mode)) :=
  path (fun power => physicalMomentum (originalParameters setup) (responseBand.frequency mode)
    (PhysicalAssemblyFields.w receipt mode power) (PhysicalAssemblyFields.potential receipt mode power)
    (PhysicalAssemblyFields.rate receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power)
    (PhysicalAssemblyFields.heightRate receipt mode power) (PhysicalAssemblyFields.height receipt mode power)
    (PhysicalLoad.coefficient receipt mode power)) (time / originalDuration receipt)

def nativeKinematicDefect {receipt : Receipt} (mode : Fin 3) (time : ℝ) : PhaseVector :=
  path (fun power => ResidualPath.kinematic (PhysicalAssemblyFields.w receipt mode power)
    (PhysicalAssemblyFields.heightRate receipt mode power)) (time / originalDuration receipt)

theorem nativeLoad_continuous {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    Continuous (nativeLoad setup mode) := (path_continuous _).comp (continuous_id.div_const _)

theorem nativeMomentumDefect_continuous {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    Continuous (nativeMomentumDefect setup mode) := (path_continuous _).comp (continuous_id.div_const _)

theorem nativeKinematicDefect_continuous {receipt : Receipt} (mode : Fin 3) :
    Continuous (nativeKinematicDefect (receipt := receipt) mode) :=
  (path_continuous _).comp (continuous_id.div_const _)

theorem nativeLoad_memLp {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    MemLp (nativeLoad setup mode) 2 (timeMeasure 0 (originalDuration receipt)) :=
  FreeSurfaceModalCandidateLift.continuous_memLp _ (nativeLoad_continuous setup mode) _ _

theorem nativeMomentumDefect_memLp {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    MemLp (nativeMomentumDefect setup mode) 2 (timeMeasure 0 (originalDuration receipt)) :=
  FreeSurfaceModalCandidateLift.continuous_memLp _ (nativeMomentumDefect_continuous setup mode) _ _

theorem nativeKinematicDefect_memLp {receipt : Receipt} (mode : Fin 3) :
    MemLp (nativeKinematicDefect (receipt := receipt) mode) 2 (timeMeasure 0 (originalDuration receipt)) :=
  FreeSurfaceModalCandidateLift.continuous_memLp _ (nativeKinematicDefect_continuous mode) _ _

theorem reconstruction_balance {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    formPivot _ _ (candidateRate setup mode time) + coupledForm _ _ (candidateForm setup mode time) -
      momentumInsert _ _ (nativeLoad setup mode time) =
        momentumInsert _ _ (nativeMomentumDefect setup mode time) +
          pivot _ _ (physicalKinematicInsert _ _ (nativeKinematicDefect (receipt := receipt) mode time)) := by
  have coefficients (power : Fin 3) := physicalResidual_split (originalParameters setup) (responseBand.frequency mode)
    (PhysicalAssemblyFields.w receipt mode power) (PhysicalAssemblyFields.potential receipt mode power)
    (PhysicalAssemblyFields.rate receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power)
    (PhysicalAssemblyFields.heightRate receipt mode power) (PhysicalAssemblyFields.height receipt mode power)
    (PhysicalLoad.coefficient receipt mode power)
  have left (power : Fin 3) :
      ResidualCharge.physicalResidual (originalParameters setup) (responseBand.frequency mode)
        (PhysicalAssemblyFields.w receipt mode power) (PhysicalAssemblyFields.potential receipt mode power)
        (PhysicalAssemblyFields.rate receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power)
        (PhysicalAssemblyFields.heightRate receipt mode power) (PhysicalAssemblyFields.height receipt mode power)
        (PhysicalLoad.coefficient receipt mode power) =
      formPivot _ _ (rateFormCoefficients setup mode power) + coupledForm _ _ (formCoefficients setup mode power) -
        momentumInsert _ _ (OriginalLoad.physical (originalParameters setup) (responseBand.frequency mode)
          (PhysicalLoad.coefficient receipt mode power)) := by
    rw [ResidualCharge.physicalResidual, rateFormCoefficients, formCoefficients,
      formPivot, ContinuousLinearMap.comp_apply, stateInclusion_encodeForm]
    rfl
  have combined := congrArg (fun c => path c (time / originalDuration receipt)) (funext coefficients)
  simp only [left, path, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_add, smul_sub] at combined
  simpa only [candidateRate, candidateForm, nativeLoad, nativeMomentumDefect, nativeKinematicDefect,
    path, map_sum, map_smul] using combined

theorem reference_subtraction {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3)
    (reference : ℝ → W (originalParameters setup).semanticPoint (responseBand.frequency mode))
    (hr : MemLp reference 2 (timeMeasure 0 (originalDuration receipt)))
    (weak : HasWeakTimeDerivative _ (responseBand.frequency mode) 0 (originalDuration receipt) reference
      (FreeSurfaceModeWeakEnergy.evolutionRhs _ _ (nativeLoad setup mode) reference)) :
    HasWeakTimeDerivative _ (responseBand.frequency mode) 0 (originalDuration receipt)
      (reference - candidateForm setup mode)
      (coupledDerivative _ _ (reference - candidateForm setup mode)
        (-nativeMomentumDefect setup mode) (nativeKinematicDefect (receipt := receipt) mode)) := by
  have difference := FreeSurfaceModeWeakUniqueness.weak_derivative_sub _ _ 0 (originalDuration receipt)
    hr (candidateForm_memLp setup mode)
    (FreeSurfaceModeWeakEnergy.evolutionRhs_memL2 _ _ (nativeLoad_memLp setup mode) hr)
    ((formPivot _ _).comp_memLp' (candidateRate_memLp setup mode)) weak (candidate_weak_time_derivative setup mode)
  have same : FreeSurfaceModeWeakEnergy.evolutionRhs _ _ (nativeLoad setup mode) reference -
      (fun t => formPivot _ _ (candidateRate setup mode t)) =
      coupledDerivative _ _ (reference - candidateForm setup mode)
        (-nativeMomentumDefect setup mode) (nativeKinematicDefect (receipt := receipt) mode) := by
    funext time
    have rate := eq_sub_of_add_eq (eq_add_of_sub_eq (reconstruction_balance setup mode time))
    simp only [Pi.sub_apply, FreeSurfaceModeWeakEnergy.evolutionRhs]
    rw [rate]
    simp only [coupledDerivative, Pi.sub_apply, Pi.neg_apply, map_sub, map_neg]
    abel
  change HasWeakTimeDerivative _ _ 0 (originalDuration receipt) (reference - candidateForm setup mode)
    (FreeSurfaceModeWeakEnergy.evolutionRhs _ _ (nativeLoad setup mode) reference -
      (fun t => formPivot _ _ (candidateRate setup mode t))) at difference
  rwa [same] at difference

theorem error_trace_and_original_initial {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3)
    (reference : ℝ → W (originalParameters setup).semanticPoint (responseBand.frequency mode))
    (referenceState : ℝ → X (originalParameters setup).semanticPoint (responseBand.frequency mode))
    (continuousReference : ContinuousOn referenceState (Icc 0 (originalDuration receipt)))
    (represents : referenceState =ᵐ[timeMeasure 0 (originalDuration receipt)] fun t => stateInclusion _ _ (reference t))
    (E0 : ℝ) (initial : ‖referenceState 0 - candidateState setup mode 0‖^2 ≤ E0) :
    ContinuousOn (referenceState - candidateState setup mode) (Icc 0 (originalDuration receipt)) ∧
      ((referenceState - candidateState setup mode) =ᵐ[timeMeasure 0 (originalDuration receipt)]
        fun t => stateInclusion _ _ ((reference - candidateForm setup mode) t)) ∧
      ‖(referenceState - candidateState setup mode) 0‖^2 ≤ E0 := by
  refine ⟨continuousReference.sub (candidateState_continuous setup mode).continuousOn, ?_, initial⟩
  filter_upwards [represents] with time htime
  simp only [Pi.sub_apply, htime, candidateState, map_sub]

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison
