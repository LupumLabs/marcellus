import Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerPhase
import Navier.Semantics.FreeSurfaceModalCandidateComparison

/-! The original receipt reconstructed on its stored-duration chart. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalPath

open Set MeasureTheory Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open Navier.FreeSurfaceResponse ResidualMoments
open TraversalContext ChargeWitness PhysicalChargeLedgerPhase
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

theorem secondL2_rate (duration : ℚ) (c : Fin 3 → ClampedPolynomial) (power : Fin 3) :
    (PhysicalRates.rate duration c power).profile.secondL2 =
      rateCoefficients (duration : ℝ) (fun index => (c index).profile.secondL2) power := by
  simpa only [ClampedPolynomial.secondL2, ← ResidualPolynomial.rational_polynomialL2,
    PhysicalRates.rate_polynomial, PhysicalRates.rate_spatial_derivative] using
      PhysicalRates.rational_rate duration (fun index => (c index).polynomial.derivative.derivative) power

private theorem modalVelocity_scale (p : Parameters) (k : Frequency)
    (w z v s : Fin 2 → Profile) (a : ℝ)
    (hw : ∀ phase, (w phase).secondL2 = a • (v phase).secondL2)
    (hz : ∀ phase, (z phase).secondL2 = a • (s phase).secondL2) :
    modalVelocity p k w z = a • modalVelocity p k v s := by
  apply PiLp.ext
  intro phase
  change strainCoordinates p.semanticPoint k (modalData p k (w phase) (z phase)) =
    a • strainCoordinates p.semanticPoint k (modalData p k (v phase) (s phase))
  rw [← map_smul]
  congr 1
  apply PiLp.ext
  intro component
  fin_cases component
  · exact hw phase
  · change p.waveNumber k • (z phase).secondL2 = a • (p.waveNumber k • (s phase).secondL2)
    rw [hz phase, smul_smul, smul_smul, mul_comm]

private theorem modalVelocity_rate (p : Parameters) (k : Frequency) (duration : ℚ)
    (w z : Fin 3 → Fin 2 → ClampedPolynomial) (power : Fin 3) :
    modalVelocity p k (fun phase => (PhysicalRates.rate duration (fun i => w i phase) power).profile)
      (fun phase => (PhysicalRates.rate duration (fun i => z i phase) power).profile) =
      rateCoefficients (duration : ℝ)
        (fun i => modalVelocity p k (fun phase => (w i phase).profile) (fun phase => (z i phase).profile)) power := by
  fin_cases power
  · apply modalVelocity_scale
    · intro phase
      exact secondL2_rate duration (fun i => w i phase) 0
    · intro phase
      exact secondL2_rate duration (fun i => z i phase) 0
  · apply modalVelocity_scale
    · intro phase
      exact secondL2_rate duration (fun i => w i phase) 1
    · intro phase
      exact secondL2_rate duration (fun i => z i phase) 1
  · have zero := modalVelocity_scale p k
      (fun phase => (PhysicalRates.rate duration (fun i => w i phase) 2).profile)
      (fun phase => (PhysicalRates.rate duration (fun i => z i phase) 2).profile)
      (fun phase => (w 0 phase).profile) (fun phase => (z 0 phase).profile) 0
      (fun phase => by simpa [rateCoefficients] using secondL2_rate duration (fun i => w i phase) 2)
      (fun phase => by simpa [rateCoefficients] using secondL2_rate duration (fun i => z i phase) 2)
    simpa [rateCoefficients] using zero

private theorem encodeForm_rate (p : Point) (k : Frequency) (duration : ℝ)
    (v : Fin 3 → V p k) (eta : Fin 3 → PhaseVector) (power : Fin 3) :
    encodeForm p k (rateCoefficients duration v power) (rateCoefficients duration eta power) =
      rateCoefficients duration (fun i => encodeForm p k (v i) (eta i)) power := by
  apply form_ext p k
  · fin_cases power <;> simp [rateCoefficients, encodeForm_velocity]
  · fin_cases power <;> simp [rateCoefficients, encodeForm_heightEnergy, smul_smul, mul_comm]

def formCoefficients {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3)
    (power : Fin 3) : W (originalParameters setup).semanticPoint (responseBand.frequency mode) :=
  encodeForm _ _
    (modalVelocity (originalParameters setup) (responseBand.frequency mode)
      (PhysicalAssemblyFields.w receipt mode power) (PhysicalAssemblyFields.potential receipt mode power))
    (PhysicalAssemblyFields.height receipt mode power)

def rateFormCoefficients {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3)
    (power : Fin 3) : W (originalParameters setup).semanticPoint (responseBand.frequency mode) :=
  encodeForm _ _
    (modalVelocity (originalParameters setup) (responseBand.frequency mode)
      (PhysicalAssemblyFields.rate receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power))
    (PhysicalAssemblyFields.heightRate receipt mode power)

theorem original_rate_coefficients {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    rateFormCoefficients setup mode = rateCoefficients (originalDuration receipt) (formCoefficients setup mode) := by
  have duration : (PhysicalInputs.durationQ receipt : ℝ) = originalDuration receipt :=
    PhysicalInputs.duration_cast receipt
  funext power
  have velocity := modalVelocity_rate (originalParameters setup) (responseBand.frequency mode)
    (PhysicalInputs.durationQ receipt)
    (fun i phase => PhysicalReconstruction.w receipt (PhysicalAssemblyFields.visit mode phase) i)
    (fun i phase => PhysicalReconstruction.zeta receipt (PhysicalAssemblyFields.visit mode phase) i) power
  have height : PhysicalAssemblyFields.heightRate receipt mode power =
      rateCoefficients (originalDuration receipt) (PhysicalAssemblyFields.height receipt mode) power := by
    rw [← duration]
    apply PiLp.ext
    intro phase
    fin_cases power <;> simp [PhysicalAssemblyFields.heightRate, PhysicalAssemblyFields.height,
      PhysicalReconstruction.etaRate, PhysicalRates.rateScalar, rateCoefficients,
      div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have velocityContact : modalVelocity (originalParameters setup) (responseBand.frequency mode)
      (PhysicalAssemblyFields.rate receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power) =
      rateCoefficients (originalDuration receipt)
        (fun i => modalVelocity (originalParameters setup) (responseBand.frequency mode)
          (PhysicalAssemblyFields.w receipt mode i) (PhysicalAssemblyFields.potential receipt mode i)) power := by
    change modalVelocity (originalParameters setup) (responseBand.frequency mode)
      (fun phase => (PhysicalRates.rate (PhysicalInputs.durationQ receipt)
        (PhysicalReconstruction.w receipt (PhysicalAssemblyFields.visit mode phase)) power).profile)
      (fun phase => (PhysicalRates.rate (PhysicalInputs.durationQ receipt)
        (PhysicalReconstruction.zeta receipt (PhysicalAssemblyFields.visit mode phase)) power).profile) =
      rateCoefficients (originalDuration receipt)
        (fun i => modalVelocity (originalParameters setup) (responseBand.frequency mode)
          (fun phase => (PhysicalReconstruction.w receipt (PhysicalAssemblyFields.visit mode phase) i).profile)
          (fun phase => (PhysicalReconstruction.zeta receipt (PhysicalAssemblyFields.visit mode phase) i).profile)) power
    simpa only [duration] using velocity
  unfold rateFormCoefficients
  rw [height, velocityContact]
  exact encodeForm_rate _ _ _ _ _ power

def candidateForm {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    W (originalParameters setup).semanticPoint (responseBand.frequency mode) :=
  path (formCoefficients setup mode) (time / originalDuration receipt)

def candidateRate {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    W (originalParameters setup).semanticPoint (responseBand.frequency mode) :=
  path (rateFormCoefficients setup mode) (time / originalDuration receipt)

def candidateState {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    X (originalParameters setup).semanticPoint (responseBand.frequency mode) :=
  stateInclusion _ _ (candidateForm setup mode time)

theorem candidateForm_derivative {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    HasDerivAt (candidateForm setup mode) (candidateRate setup mode time) time := by
  unfold candidateForm candidateRate
  rw [original_rate_coefficients]
  exact PhysicalRates.physical_path_derivative _ (duration_positive setup).ne' _ time

theorem candidateForm_continuous {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    Continuous (candidateForm setup mode) :=
  (path_continuous _).comp (continuous_id.div_const _)

theorem candidateRate_continuous {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    Continuous (candidateRate setup mode) :=
  (path_continuous _).comp (continuous_id.div_const _)

theorem candidateState_continuous {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    Continuous (candidateState setup mode) :=
  (stateInclusion _ _).continuous.comp (candidateForm_continuous setup mode)

theorem candidateState_derivative {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    HasDerivAt (candidateState setup mode)
      (stateInclusion _ _ (candidateRate setup mode time)) time :=
  (stateInclusion _ _).hasFDerivAt.comp_hasDerivAt time (candidateForm_derivative setup mode time)

theorem candidateForm_memLp {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    MemLp (candidateForm setup mode) 2 (timeMeasure 0 (originalDuration receipt)) :=
  FreeSurfaceModalCandidateLift.continuous_memLp _ (candidateForm_continuous setup mode) _ _

theorem candidateRate_memLp {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    MemLp (candidateRate setup mode) 2 (timeMeasure 0 (originalDuration receipt)) :=
  FreeSurfaceModalCandidateLift.continuous_memLp _ (candidateRate_continuous setup mode) _ _

theorem candidateState_memLp {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    MemLp (candidateState setup mode) 2 (timeMeasure 0 (originalDuration receipt)) :=
  FreeSurfaceModalCandidateLift.continuous_memLp _ (candidateState_continuous setup mode) _ _

theorem candidate_weak_time_derivative {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    HasWeakTimeDerivative _ (responseBand.frequency mode) 0 (originalDuration receipt)
      (candidateForm setup mode) (fun t => formPivot _ _ (candidateRate setup mode t)) :=
  FreeSurfaceModalCandidateComparison.classical_weak_identity _ _ (duration_positive setup) _ _
    (candidateForm_derivative setup mode) (candidateRate_continuous setup mode)

theorem candidateForm_start {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) :
    candidateForm setup mode 0 = formCoefficients setup mode 0 := by
  simp [candidateForm, path, Fin.sum_univ_three]

theorem original_rate_coordinates {receipt : Receipt} (setup : SetupWitness receipt)
    (mode : Fin 3) (phase : Fin 2) (base : free_surface.response.residual.Workspace)
    (complete : ReconstructionPrefix.Completed receipt setup.inputs (PhysicalAssemblyFields.visit mode phase) base)
    (power : Fin 3) :
    formVelocity _ _ (rateFormCoefficients setup mode power) phase =
      strainCoordinates (originalParameters setup).semanticPoint (responseBand.frequency mode)
        (WithLp.toLp 2 ![
          FreeSurfacePolynomialDenotation.rational
            ((PhysicalInputs.basisScaleQ setup.inputs * PhysicalInputs.durationQ receipt)⁻¹ •
              ResidualAssemblyPolynomial.coefficientPolynomial base.w power.val 2 true),
          (originalParameters setup).waveNumber (responseBand.frequency mode) •
            FreeSurfacePolynomialDenotation.rational
              ((PhysicalInputs.basisScaleQ setup.inputs * PhysicalInputs.durationQ receipt)⁻¹ •
                ResidualAssemblyPolynomial.coefficientPolynomial base.chi power.val 1 true)]) ∧
      formPhysicalHeight _ _ (rateFormCoefficients setup mode power) phase =
        ((KinematicAssembly.rateValue base power.val : ℚ) /
          (PhysicalInputs.basisScaleQ setup.inputs * PhysicalInputs.durationQ receipt) : ℚ) := by
  have w := PhysicalReconstruction.w_rate_normalized setup.context complete power 2
  have z := PhysicalReconstruction.chi_rate_normalized setup.context complete power 1
  constructor
  · rw [w, z]
    simp only [rateFormCoefficients, encodeForm_velocity, modalVelocity, modalScalar, modalData,
      PiLp.toLp_apply, PhysicalAssemblyFields.rate, PhysicalAssemblyFields.potentialRate,
      ClampedPolynomial.secondL2]
    rfl
  · rw [PhysicalReconstruction.eta_rate_normalized setup.context complete]
    rw [rateFormCoefficients, encodeForm_physicalHeight]
    rfl

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalPath
