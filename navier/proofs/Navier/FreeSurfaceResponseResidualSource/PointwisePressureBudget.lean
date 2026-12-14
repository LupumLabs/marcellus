import Navier.FreeSurfaceResponseResidualSource.StoredPressureObservation

/-! Fixed-load pointwise budgets for the stored pressure and normal stress.

The signed rate correction is retained before its energy-dual majorant is used.
All comparisons use one active family, physical parameter point and depth.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PointwisePressureBudget

open Matrix
open free_surface.response hiding Parameters
open Navier.FreeSurfaceResponse FiniteErrorTransport
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction
open StoredPressureObservation
open TraversalContext (SetupContext)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def stateDifference {n : ℕ} (p : Parameters) (k : Frequency) (first second : State n) : State n :=
  PhysicalScaling.scale p k first - PhysicalScaling.scale p k second

def defectDifference {n : ℕ} (p : Parameters) (k : Frequency) (load : OriginalLoad.Load)
    (phase : Fin 2) (first firstRate second secondRate : State n) : State n :=
  rateDefect p k load phase first firstRate - rateDefect p k load phase second secondRate

def correction {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ) (difference : State n) : ℝ :=
  (FiniteGram.relativeSquare p k)⁻¹ * FiniteObservation.slopeRow n r difference

def rateBound (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) : ℝ :=
  (FiniteGram.relativeSquare p k)⁻¹ *
    FiniteObservation.dualNorm p k (FiniteObservation.slopeCoefficients n r)

theorem coefficients_nonnegative (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) :
    0 ≤ FiniteObservation.pressureBound p k n r ∧
      0 ≤ FiniteObservation.normalStressBound p k n r ∧ 0 ≤ rateBound p k n r := by
  refine ⟨FiniteObservation.dualNorm_nonnegative _ _ _,
    FiniteObservation.dualNorm_nonnegative _ _ _, ?_⟩
  exact mul_nonneg (inv_nonneg.mpr (FiniteGram.relativeSquare_positive p k).le)
    (FiniteObservation.dualNorm_nonnegative _ _ _)

theorem correction_bound {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (difference : State n) :
    |correction p k r difference| ≤ rateBound p k n r *
      energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) difference := by
  have positive := (FiniteGram.relativeSquare_positive p k).le
  rw [correction, abs_mul, abs_of_nonneg (inv_nonneg.mpr positive)]
  simpa only [rateBound, mul_assoc, FiniteObservation.slopeRow] using (mul_le_mul_of_nonneg_left
    (FiniteObservation.row_energy_bound p k (FiniteObservation.slopeCoefficients n r) difference)
    (inv_nonneg.mpr positive))

theorem common_load_differences {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (first firstRate second secondRate : Fin 2 → State n) :
    (rawPressure p k r first firstRate) phase - (rawPressure p k r second secondRate) phase =
        FiniteObservation.pressureRow p k n r (stateDifference p k (first phase) (second phase)) -
          correction p k r (defectDifference p k load phase
            (first phase) (firstRate phase) (second phase) (secondRate phase)) ∧
      (rawNormalStress p k r first firstRate) phase - (rawNormalStress p k r second secondRate) phase =
        FiniteObservation.normalStressRow p k n r (stateDifference p k (first phase) (second phase)) +
          correction p k r (defectDifference p k load phase
            (first phase) (firstRate phase) (second phase) (secondRate phase)) := by
  constructor
  · rw [raw_pressure_correction p k r load, raw_pressure_correction p k r load]
    simp only [correction, defectDifference, map_sub]
    have compared := FiniteObservation.pressure_common_load_error p k r load phase
      (PhysicalScaling.scale p k (first phase)) (PhysicalScaling.scale p k (second phase))
    dsimp only [stateDifference]
    linear_combination compared
  · rw [raw_normalStress_correction p k r load, raw_normalStress_correction p k r load]
    simp only [correction, defectDifference, map_sub]
    have compared := FiniteObservation.normalStress_common_load_error p k r load phase
      (PhysicalScaling.scale p k (first phase)) (PhysicalScaling.scale p k (second phase))
    dsimp only [stateDifference]
    linear_combination compared

theorem corrected_difference_bounds {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (first firstRate second secondRate : Fin 2 → State n) :
    |(rawPressure p k r first firstRate) phase - (rawPressure p k r second secondRate) phase +
        correction p k r (defectDifference p k load phase
          (first phase) (firstRate phase) (second phase) (secondRate phase))| ≤
      FiniteObservation.pressureBound p k n r * energyNorm (PhysicalScaling.mass p k n)
        (PhysicalScaling.kappa p k) (stateDifference p k (first phase) (second phase)) ∧
      |(rawNormalStress p k r first firstRate) phase - (rawNormalStress p k r second secondRate) phase -
        correction p k r (defectDifference p k load phase
          (first phase) (firstRate phase) (second phase) (secondRate phase))| ≤
      FiniteObservation.normalStressBound p k n r * energyNorm (PhysicalScaling.mass p k n)
        (PhysicalScaling.kappa p k) (stateDifference p k (first phase) (second phase)) := by
  obtain ⟨pressure, stress⟩ := common_load_differences p k r load phase first firstRate second secondRate
  rw [pressure, sub_add_cancel, stress, add_sub_cancel_right]
  exact ⟨FiniteObservation.pressure_energy_bound _ _ _ _,
    FiniteObservation.normalStress_energy_bound _ _ _ _⟩

theorem radii_nonnegative {n : ℕ} (p : Parameters) (k : Frequency) (x e : State n) (R S : ℝ)
    (stateError : energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) x ≤ R)
    (rateError : energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) e ≤ S) :
    0 ≤ R ∧ 0 ≤ S :=
  ⟨(energyNorm_nonnegative _ _ _).trans stateError, (energyNorm_nonnegative _ _ _).trans rateError⟩

theorem corrected_enclosures {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (first firstRate second secondRate : Fin 2 → State n)
    (R : ℝ)
    (stateError : energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k)
      (stateDifference p k (first phase) (second phase)) ≤ R) :
    let c := correction p k r (defectDifference p k load phase
      (first phase) (firstRate phase) (second phase) (secondRate phase))
    ((rawPressure p k r second secondRate) phase - c - FiniteObservation.pressureBound p k n r * R ≤
        (rawPressure p k r first firstRate) phase ∧
      (rawPressure p k r first firstRate) phase ≤
        (rawPressure p k r second secondRate) phase - c + FiniteObservation.pressureBound p k n r * R) ∧
    ((rawNormalStress p k r second secondRate) phase + c - FiniteObservation.normalStressBound p k n r * R ≤
        (rawNormalStress p k r first firstRate) phase ∧
      (rawNormalStress p k r first firstRate) phase ≤
        (rawNormalStress p k r second secondRate) phase + c + FiniteObservation.normalStressBound p k n r * R) := by
  obtain ⟨pressure, stress⟩ := corrected_difference_bounds p k r load phase first firstRate second secondRate
  obtain ⟨bp, bt, _⟩ := coefficients_nonnegative p k n r
  have pressureEstimate := pressure.trans (mul_le_mul_of_nonneg_left stateError bp)
  have stressEstimate := stress.trans (mul_le_mul_of_nonneg_left stateError bt)
  obtain ⟨pl, pu⟩ := abs_le.mp pressureEstimate
  obtain ⟨tl, tu⟩ := abs_le.mp stressEstimate
  dsimp only
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem pointwise_budget {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (first firstRate second secondRate : Fin 2 → State n)
    (R S : ℝ)
    (stateError : energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k)
      (stateDifference p k (first phase) (second phase)) ≤ R)
    (rateError : energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k)
      (defectDifference p k load phase (first phase) (firstRate phase) (second phase) (secondRate phase)) ≤ S) :
    |(rawPressure p k r first firstRate) phase - (rawPressure p k r second secondRate) phase| ≤
        FiniteObservation.pressureBound p k n r * R + rateBound p k n r * S ∧
      |(rawNormalStress p k r first firstRate) phase - (rawNormalStress p k r second secondRate) phase| ≤
        FiniteObservation.normalStressBound p k n r * R + rateBound p k n r * S := by
  obtain ⟨pressure, stress⟩ := common_load_differences p k r load phase first firstRate second secondRate
  obtain ⟨bp, bt, br⟩ := coefficients_nonnegative p k n r
  have correctionEstimate := (correction_bound p k r
    (defectDifference p k load phase (first phase) (firstRate phase) (second phase) (secondRate phase))).trans
      (mul_le_mul_of_nonneg_left rateError br)
  constructor
  · rw [pressure]
    exact (abs_sub _ _).trans (add_le_add
      ((FiniteObservation.pressure_energy_bound _ _ _ _).trans
        (mul_le_mul_of_nonneg_left stateError bp)) correctionEstimate)
  · rw [stress]
    exact (abs_add_le _ _).trans (add_le_add
      ((FiniteObservation.normalStress_energy_bound _ _ _ _).trans
        (mul_le_mul_of_nonneg_left stateError bt)) correctionEstimate)

def visit (mode : Fin 3) (phase : Fin 2) : Fin 6 :=
  ⟨2 * mode.val + phase.val, by have := mode.isLt; have := phase.isLt; omega⟩

def emittedPressure {receipt : free_surface.response.Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (base : residual.Workspace) (point : StoredPressureObservation.Point) : ℝ :=
  let p := parameters context
  let k := responseBand.frequency mode
  p.physical.1.viscosity / p.physical.1.depth *
      ((p.waveSquare k * p.physical.1.depth ^ 2)⁻¹ * storageJet context base point 3 false -
        storageJet context base point 1 false) -
    p.physical.1.density / (p.waveSquare k * p.physical.1.depth) * storageJet context base point 1 true

def emittedNormalStress {receipt : free_surface.response.Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (base : residual.Workspace) (point : StoredPressureObservation.Point) : ℝ :=
  (2 * (parameters context).physical.1.viscosity / (parameters context).physical.1.depth) *
      storageJet context base point 1 false - emittedPressure context mode base point

theorem emitted_outputs {receipt : free_surface.response.Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (base : residual.Workspace) (complete : ReconstructionPrefix.Completed receipt inputs (visit mode phase) base)
    (point : StoredPressureObservation.Point) :
    emittedPressure context mode base point = (storedPressure context mode point) phase ∧
      emittedNormalStress context mode base point = (storedNormalStress context mode point) phase := by
  have wr := emitted_value_jet context mode phase base complete point 1
  have wrrr := emitted_value_jet context mode phase base complete point 3
  have wrt := emitted_rate_jet context mode phase base complete point 1
  constructor
  · simp only [emittedPressure, wr, wrrr, wrt, storedPressure, PressureTransfer.phasePressure,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · simp only [emittedNormalStress, emittedPressure, wr, wrrr, wrt, storedNormalStress,
      PressureTransfer.phaseNormalStress, PressureTransfer.phasePressure,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

theorem stored_outputs {receipt : free_surface.response.Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : StoredPressureObservation.Point) :
    storedPressure context mode point = rawPressure (parameters context) (responseBand.frequency mode) point.depth
        (fun phase => sample context mode phase point.theta) (fun phase => sampleRate context mode phase point.theta) ∧
      storedNormalStress context mode point = rawNormalStress (parameters context) (responseBand.frequency mode) point.depth
        (fun phase => sample context mode phase point.theta) (fun phase => sampleRate context mode phase point.theta) := by
  constructor
  · rw [stored_pressure_correction context mode point,
      raw_pressure_correction _ _ _ (load receipt mode point.theta)]
    rfl
  · rw [stored_normalStress_correction context mode point,
      raw_normalStress_correction _ _ _ (load receipt mode point.theta)]
    rfl

theorem emitted_common_load_differences {receipt : free_surface.response.Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (base : residual.Workspace) (complete : ReconstructionPrefix.Completed receipt inputs (visit mode phase) base)
    (point : StoredPressureObservation.Point) (second secondRate : Fin 2 → State (count receipt)) :
    let p := parameters context
    let k := responseBand.frequency mode
    let x := stateDifference p k (sample context mode phase point.theta) (second phase)
    let c := correction p k point.depth (defectDifference p k (load receipt mode point.theta) phase
      (sample context mode phase point.theta) (sampleRate context mode phase point.theta)
      (second phase) (secondRate phase))
    emittedPressure context mode base point - (rawPressure p k point.depth second secondRate) phase =
        FiniteObservation.pressureRow p k (count receipt) point.depth x - c ∧
      emittedNormalStress context mode base point - (rawNormalStress p k point.depth second secondRate) phase =
        FiniteObservation.normalStressRow p k (count receipt) point.depth x + c := by
  obtain ⟨pressure, stress⟩ := emitted_outputs context mode phase base complete point
  obtain ⟨storedPressure, storedStress⟩ := stored_outputs context mode point
  dsimp only
  rw [pressure, stress, storedPressure, storedStress]
  exact common_load_differences _ _ _ (load receipt mode point.theta) phase _ _ second secondRate

theorem emitted_pointwise_budget {receipt : free_surface.response.Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (base : residual.Workspace) (complete : ReconstructionPrefix.Completed receipt inputs (visit mode phase) base)
    (point : StoredPressureObservation.Point) (second secondRate : Fin 2 → State (count receipt)) (R S : ℝ)
    (stateError : energyNorm (PhysicalScaling.mass (parameters context) (responseBand.frequency mode) (count receipt))
      (PhysicalScaling.kappa (parameters context) (responseBand.frequency mode))
      (stateDifference (parameters context) (responseBand.frequency mode)
        (sample context mode phase point.theta) (second phase)) ≤ R)
    (rateError : energyNorm (PhysicalScaling.mass (parameters context) (responseBand.frequency mode) (count receipt))
      (PhysicalScaling.kappa (parameters context) (responseBand.frequency mode))
      (defectDifference (parameters context) (responseBand.frequency mode) (load receipt mode point.theta) phase
        (sample context mode phase point.theta) (sampleRate context mode phase point.theta)
        (second phase) (secondRate phase)) ≤ S) :
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
        (Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (Navier.FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
      ok (some (packet receipt mode phase)) ∧
    load receipt mode point.theta = OriginalLoad.affine
      (Navier.FreeSurfaceResponseSource.Data.capturedLoad (packet receipt mode phase) 0)
      (Navier.FreeSurfaceResponseSource.Data.capturedLoad (packet receipt mode phase) 1) point.theta ∧
    (|(emittedPressure context mode base point) -
        (rawPressure (parameters context) (responseBand.frequency mode) point.depth second secondRate) phase| ≤
      FiniteObservation.pressureBound (parameters context) (responseBand.frequency mode) (count receipt) point.depth * R +
        rateBound (parameters context) (responseBand.frequency mode) (count receipt) point.depth * S) ∧
    (|(emittedNormalStress context mode base point) -
        (rawNormalStress (parameters context) (responseBand.frequency mode) point.depth second secondRate) phase| ≤
      FiniteObservation.normalStressBound (parameters context) (responseBand.frequency mode) (count receipt) point.depth * R +
        rateBound (parameters context) (responseBand.frequency mode) (count receipt) point.depth * S) := by
  obtain ⟨pressure, stress⟩ := emitted_outputs context mode phase base complete point
  obtain ⟨storedPressure, storedStress⟩ := stored_outputs context mode point
  refine ⟨actual_capture receipt mode phase, captured_load receipt mode phase point.theta, ?_⟩
  rw [pressure, stress, storedPressure, storedStress]
  exact pointwise_budget _ _ _ (load receipt mode point.theta) phase _ _ second secondRate R S stateError rateError

def endpointPoint (side : EndpointSide) (depth : ℝ) (admitted : depth ∈ Set.Icc (0 : ℝ) 1) : StoredPressureObservation.Point where
  theta := side.theta
  depth := depth
  theta_mem := by cases side <;> norm_num [EndpointSide.theta]
  depth_mem := admitted

theorem endpoint_rate {receipt : free_surface.response.Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (side : EndpointSide)
    (depth : ℝ) (admitted : depth ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (physicalPath context mode phase)
      (sampleRate context mode phase (endpointPoint side depth admitted).theta)
      (Set.Icc 0 (duration receipt)) (duration receipt * side.theta) :=
  endpoint_derivative context mode phase side

namespace Examples

abbrev parameters := PhysicalScaling.Examples.parameters
abbrev direction := PhysicalScaling.Examples.direction
abbrev load := PhysicalScaling.Examples.load

theorem identical_reconstructions {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (y rate : Fin 2 → State n) :
    stateDifference p k (y phase) (y phase) = 0 ∧
      defectDifference p k load phase (y phase) (rate phase) (y phase) (rate phase) = 0 ∧
      correction p k r (defectDifference p k load phase (y phase) (rate phase) (y phase) (rate phase)) = 0 ∧
      (rawPressure p k r y rate) phase - (rawPressure p k r y rate) phase = 0 ∧
      (rawNormalStress p k r y rate) phase - (rawNormalStress p k r y rate) phase = 0 := by
  simp [stateDifference, defectDifference, correction]

theorem equal_state_signed_correction {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (y firstRate secondRate : Fin 2 → State n) :
    (rawPressure p k r y firstRate) phase - (rawPressure p k r y secondRate) phase =
        -correction p k r (defectDifference p k load phase
          (y phase) (firstRate phase) (y phase) (secondRate phase)) ∧
      (rawNormalStress p k r y firstRate) phase - (rawNormalStress p k r y secondRate) phase =
        correction p k r (defectDifference p k load phase
          (y phase) (firstRate phase) (y phase) (secondRate phase)) := by
  simpa [stateDifference] using common_load_differences p k r load phase y firstRate y secondRate

theorem nonunit_signed_correction (phase : Fin 2) :
    correction parameters direction (1/2) (defectDifference parameters direction load phase
      (StoredPressureObservation.Examples.beValue StoredPressureObservation.Examples.next 0 phase)
      (StoredPressureObservation.Examples.beRate StoredPressureObservation.Examples.changed 0 phase)
      (StoredPressureObservation.Examples.beValue StoredPressureObservation.Examples.next 0 phase)
      (StoredPressureObservation.Examples.beRate StoredPressureObservation.Examples.next 0 phase)) =
      (![(3/200 : ℝ),3/100] : Fin 2 → ℝ) phase := by
  have compared := (equal_state_signed_correction parameters direction (1/2) load phase
    (StoredPressureObservation.Examples.beValue StoredPressureObservation.Examples.next 0)
    (StoredPressureObservation.Examples.beRate StoredPressureObservation.Examples.changed 0)
    (StoredPressureObservation.Examples.beRate StoredPressureObservation.Examples.next 0)).1
  have value := congrArg (fun v : PhaseVector => v phase)
    StoredPressureObservation.Examples.nonunit_pressure_rate_difference
  simp only [PiLp.sub_apply] at value
  rw [compared] at value
  fin_cases phase <;> norm_num at value ⊢ <;> linarith

theorem nonunit_rate_correction_positive (phase : Fin 2) :
    0 < correction parameters direction (1/2) (defectDifference parameters direction load phase
      (StoredPressureObservation.Examples.beValue StoredPressureObservation.Examples.next 0 phase)
      (StoredPressureObservation.Examples.beRate StoredPressureObservation.Examples.changed 0 phase)
      (StoredPressureObservation.Examples.beValue StoredPressureObservation.Examples.next 0 phase)
      (StoredPressureObservation.Examples.beRate StoredPressureObservation.Examples.next 0 phase)) := by
  rw [nonunit_signed_correction]
  fin_cases phase <;> norm_num

theorem oblique_cartesian_load_budget (r : ℝ) (phase : Fin 2)
    (first firstRate second secondRate : Fin 2 → State 2) (R S : ℝ)
    (stateError : energyNorm (PhysicalScaling.mass parameters direction 2)
      (PhysicalScaling.kappa parameters direction)
      (stateDifference parameters direction (first phase) (second phase)) ≤ R)
    (rateError : energyNorm (PhysicalScaling.mass parameters direction 2)
      (PhysicalScaling.kappa parameters direction)
      (defectDifference parameters direction load phase
        (first phase) (firstRate phase) (second phase) (secondRate phase)) ≤ S) :
    |(rawPressure parameters direction r first firstRate) phase -
        (rawPressure parameters direction r second secondRate) phase| ≤
        FiniteObservation.pressureBound parameters direction 2 r * R + rateBound parameters direction 2 r * S ∧
      |(rawNormalStress parameters direction r first firstRate) phase -
        (rawNormalStress parameters direction r second secondRate) phase| ≤
        FiniteObservation.normalStressBound parameters direction 2 r * R + rateBound parameters direction 2 r * S :=
  pointwise_budget _ _ _ _ _ _ _ _ _ _ _ stateError rateError

theorem negative_radius_rejected {n : ℕ} (p : Parameters) (k : Frequency) (x : State n) (R : ℝ)
    (negative : R < 0) :
    ¬energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) x ≤ R := by
  have nonnegative := energyNorm_nonnegative (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) x
  linarith

end Examples

end
end Navier.FreeSurfaceResponseResidualSource.PointwisePressureBudget
