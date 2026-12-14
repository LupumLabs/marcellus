import Navier.FreeSurfaceResponse.FiniteObservation
import Navier.FreeSurfaceResponseResidualSource.PhysicalReconstruction
import Navier.FreeSurfaceResponseResidualSource.PhysicalLoad
import Navier.FreeSurfaceResponseSource.Data
import Navier.FreeSurfaceResponseSource.Basis

/-! Original pressure on one receipt's stored-duration polynomial.

The producer contact is to captured words and exact integer reconstruction.
Stored derivatives are retained; their finite ODE defect is an explicit
pressure correction. No binary64 bulk-readout or continuum theorem is asserted.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.StoredPressureObservation

open Matrix Polynomial
open free_surface.response hiding Parameters
open Navier.FreeSurfaceResponse FiniteErrorTransport
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction
open TraversalContext (SetupContext)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def rateDefect {n : ℕ} (p : Parameters) (k : Frequency) (load : OriginalLoad.Load)
    (phase : Fin 2) (y rate : State n) : State n :=
  (PhysicalScaling.clockRate p)⁻¹ • PhysicalScaling.scale p k rate -
    (generator (PhysicalScaling.mass p k n) (PhysicalScaling.strain p k n)
        (PhysicalScaling.top n) (PhysicalScaling.kappa p k) *ᵥ PhysicalScaling.scale p k y +
      FiniteEvolution.forcing (PhysicalScaling.mass p k n)
        (PhysicalScaling.force p k n load phase))

def rawPressure {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (y rate : Fin 2 → State n) : PhaseVector :=
  PressureTransfer.phasePressure p k (FiniteObservation.phaseSlope r y)
    (FiniteObservation.phaseThird r y) (FiniteObservation.phaseSlope r rate)

def rawNormalStress {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (y rate : Fin 2 → State n) : PhaseVector :=
  PressureTransfer.phaseNormalStress p k (FiniteObservation.phaseSlope r y)
    (FiniteObservation.phaseThird r y) (FiniteObservation.phaseSlope r rate)

private theorem slope_scale {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (x : State n) :
    FiniteObservation.slopeRow n r (PhysicalScaling.scale p k x) =
      PhysicalScaling.velocityScale p * FiniteObservation.slopeRow n r x := by
  simp [FiniteObservation.slopeRow, FiniteObservation.row, FiniteObservation.slopeCoefficients,
    PhysicalScaling.scale, dotProduct, Fintype.sum_sum_type, Finset.mul_sum, mul_left_comm]

private theorem third_scale {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (x : State n) :
    FiniteObservation.thirdRow n r (PhysicalScaling.scale p k x) =
      PhysicalScaling.velocityScale p * FiniteObservation.thirdRow n r x := by
  simp [FiniteObservation.thirdRow, FiniteObservation.row, FiniteObservation.thirdCoefficients,
    PhysicalScaling.scale, dotProduct, Fintype.sum_sum_type, Finset.mul_sum, mul_left_comm]

theorem raw_pressure_correction {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (y rate : Fin 2 → State n) :
    rawPressure p k r y rate = WithLp.toLp 2 (fun phase =>
      FiniteObservation.pressure p k n r load phase (PhysicalScaling.scale p k (y phase)) -
        (FiniteGram.relativeSquare p k)⁻¹ *
          FiniteObservation.slopeRow n r (rateDefect p k load phase (y phase) (rate phase))) := by
  unfold rawPressure
  rw [PhysicalScaling.pressure_units]
  apply PiLp.ext
  intro phase
  have defect : FiniteObservation.slopeRow n r
      (rateDefect p k load phase (y phase) (rate phase)) =
      (PhysicalScaling.clockRate p)⁻¹ *
          (PhysicalScaling.velocityScale p * FiniteObservation.slopeRow n r (rate phase)) -
        (FiniteObservation.slopeRow n r
            (generator (PhysicalScaling.mass p k n) (PhysicalScaling.strain p k n)
              (PhysicalScaling.top n) (PhysicalScaling.kappa p k) *ᵥ PhysicalScaling.scale p k (y phase)) +
          FiniteObservation.slopeRow n r
            (FiniteEvolution.forcing (PhysicalScaling.mass p k n)
              (PhysicalScaling.force p k n load phase))) := by
    simp only [rateDefect, map_sub, map_add, map_smul, slope_scale, smul_eq_mul]
  simp only [FiniteObservation.phaseSlope, FiniteObservation.phaseThird,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [FiniteObservation.pressure, FiniteObservation.pressureRow_eq,
    FiniteObservation.pressureFeed, slope_scale, third_scale, defect]
  ring

theorem raw_normalStress_correction {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (y rate : Fin 2 → State n) :
    rawNormalStress p k r y rate = WithLp.toLp 2 (fun phase =>
      FiniteObservation.normalStress p k n r load phase (PhysicalScaling.scale p k (y phase)) +
        (FiniteGram.relativeSquare p k)⁻¹ *
          FiniteObservation.slopeRow n r (rateDefect p k load phase (y phase) (rate phase))) := by
  unfold rawNormalStress
  rw [PhysicalScaling.normalStress_units]
  change (2 : ℝ) • (PhysicalScaling.velocityScale p • FiniteObservation.phaseSlope r y) -
    rawPressure p k r y rate = _
  rw [raw_pressure_correction p k r load]
  apply PiLp.ext
  intro phase
  simp only [FiniteObservation.phaseSlope, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [FiniteObservation.normalStress_eq, slope_scale]
  ring

theorem same_state_unequal_rates {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (y first second : Fin 2 → State n) :
    rawPressure p k r y second - rawPressure p k r y first =
        WithLp.toLp 2 (fun phase =>
          -(p.physical.1.density / (p.waveSquare k * p.physical.1.depth)) *
            (FiniteObservation.slopeRow n r (second phase) - FiniteObservation.slopeRow n r (first phase))) ∧
      rawNormalStress p k r y second - rawNormalStress p k r y first =
        -(rawPressure p k r y second - rawPressure p k r y first) := by
  constructor
  · apply PiLp.ext
    intro phase
    simp only [rawPressure, PressureTransfer.phasePressure, FiniteObservation.phaseSlope,
      FiniteObservation.phaseThird, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · apply PiLp.ext
    intro phase
    simp only [rawNormalStress, rawPressure, PressureTransfer.phaseNormalStress,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring

structure Point where
  theta : ℝ
  depth : ℝ
  theta_mem : theta ∈ Set.Icc (0 : ℝ) 1
  depth_mem : depth ∈ Set.Icc (0 : ℝ) 1

inductive EndpointSide where
  | start
  | finish

def EndpointSide.theta : EndpointSide → ℝ | .start => 0 | .finish => 1

def count (receipt : Receipt) : ℕ := receipt.operator.order.poloidal.val

def shapeIndex {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (i : Fin (count receipt)) : Fin 8 :=
  ⟨i.val, lt_of_lt_of_le i.isLt context.order.poloidal_upper⟩

def parameters {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) : Parameters :=
  (PhysicalInputs.parameterWords receipt inputs context).parameters

def duration (receipt : Receipt) : ℝ := (PhysicalInputs.durationQ receipt : ℝ)

private def visit (mode : Fin 3) (phase : Fin 2) : Fin 6 :=
  ⟨2 * mode.val + phase.val, by have := mode.isLt; have := phase.isLt; omega⟩

private theorem visit_mode (mode : Fin 3) (phase : Fin 2) :
    ReconstructionPrefix.mode (visit mode phase) = mode := by
  apply Fin.ext
  simp only [visit, ReconstructionPrefix.mode]
  have := phase.isLt
  omega

private theorem visit_phase (mode : Fin 3) (phase : Fin 2) :
    ReconstructionPrefix.phase (visit mode phase) = phase := by
  apply Fin.ext
  simp only [visit, ReconstructionPrefix.phase]
  have := phase.isLt
  omega

def vertex {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (stage : Fin 3) :
    State (count receipt) :=
  Sum.elim (fun i => (PhysicalCoefficients.wordQ receipt mode phase 0 (shapeIndex context i) stage : ℝ))
    (fun _ => (PhysicalCoefficients.wordQ receipt mode phase 2 0 stage : ℝ))

def coefficients {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    State (count receipt) :=
  Sum.elim (fun i => (PhysicalCoefficients.amplitude receipt mode phase 0 (shapeIndex context i) power : ℝ))
    (fun _ => (PhysicalCoefficients.eta receipt mode phase power : ℝ))

def rateCoefficients {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    State (count receipt) := fun coordinate =>
  ResidualMoments.rateCoefficients (duration receipt)
    (fun j => coefficients context mode phase j coordinate) power

def sample {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (theta : ℝ) :
    State (count receipt) := fun coordinate =>
  ResidualMoments.path (fun power => coefficients context mode phase power coordinate) theta

def sampleRate {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (theta : ℝ) :
    State (count receipt) := fun coordinate =>
  ResidualMoments.path (fun power => rateCoefficients context mode phase power coordinate) theta

def physicalPath {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (time : ℝ) :
    State (count receipt) := sample context mode phase (time / duration receipt)

def load (receipt : Receipt) (mode : Fin 3) (theta : ℝ) : OriginalLoad.Load :=
  OriginalLoad.affine (PhysicalLoad.endpoint receipt false mode) (PhysicalLoad.endpoint receipt true mode) theta

theorem duration_original (receipt : Receipt) : duration receipt = wordValue receipt.duration.bits.val :=
  PhysicalInputs.duration_cast receipt

theorem duration_positive {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) : 0 < duration receipt := by
  change 0 < (PhysicalInputs.durationQ receipt : ℝ)
  exact_mod_cast PhysicalInputs.duration_positive context

theorem physical_derivative {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (time : ℝ) :
    HasDerivAt (physicalPath context mode phase)
      (sampleRate context mode phase (time / duration receipt)) time := by
  apply hasDerivAt_pi.mpr
  intro coordinate
  exact PhysicalRates.physical_path_derivative (duration receipt)
    (duration_positive context).ne' (fun power => coefficients context mode phase power coordinate) time

theorem endpoint_time_mem {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (side : EndpointSide) :
    duration receipt * side.theta ∈ Set.Icc 0 (duration receipt) := by
  cases side <;> simp [EndpointSide.theta, (duration_positive context).le]

theorem endpoint_derivative {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (side : EndpointSide) :
    HasDerivWithinAt (physicalPath context mode phase)
      (sampleRate context mode phase side.theta) (Set.Icc 0 (duration receipt))
        (duration receipt * side.theta) := by
  have derivative := physical_derivative context mode phase (duration receipt * side.theta)
  have clock : duration receipt * side.theta / duration receipt = side.theta := by
    field_simp [(duration_positive context).ne']
  rw [clock] at derivative
  exact derivative.hasDerivWithinAt

theorem basis_contact {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (i : Fin (count receipt)) :
    (IntegratedLegendre.basis (count receipt) i).polynomial =
      (Navier.FreeSurfaceResponse.poloidal (shapeIndex context i)).polynomial := by
  change (IntegratedLegendre.basis 8 (shapeIndex context i)).polynomial = _
  exact IntegratedLegendre.poloidal_first_eight _

theorem successful_basis_descriptor (index power : Usize)
    (returned : NavierFreeSurfaceResponseSource.free_surface.response.basis.RationalCoefficient)
    (called : NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient
      index power = ok (some returned)) :
    ∃ i : Fin 8, i.val = index.val ∧ power.val ≤ 9 ∧ 0 < returned.denominator.val ∧
      Navier.FreeSurfaceResponseSource.Basis.rationalValue returned =
        (IntegratedLegendre.basis 8 i).polynomial.coeff power.val := by
  obtain ⟨i, same, bounded, positive, meaning⟩ :=
    Navier.FreeSurfaceResponseSource.Basis.poloidal_successful index power returned called
  refine ⟨i, same, bounded, positive, ?_⟩
  rw [IntegratedLegendre.poloidal_first_eight]
  exact meaning

theorem euler_coefficients {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (method : receipt.method = .BackwardEuler) (power : Fin 3) (coordinate : Fin (count receipt) ⊕ Unit) :
    coefficients context mode phase power coordinate =
      ResidualMoments.eulerCoefficients (vertex context mode phase 0 coordinate)
        (vertex context mode phase 1 coordinate) power := by
  cases coordinate with
  | inl i =>
    simpa only [coefficients, vertex, Sum.elim_inl, PhysicalWords.wordQ_cast] using
      PhysicalReconstruction.original_euler receipt mode phase 0 (shapeIndex context i) power method
  | inr i =>
    simpa only [coefficients, vertex, Sum.elim_inr, PhysicalCoefficients.eta, PhysicalWords.wordQ_cast] using
      PhysicalReconstruction.original_euler receipt mode phase 2 0 power method

theorem radau_coefficients {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (method : receipt.method = .RadauIIA) (power : Fin 3) (coordinate : Fin (count receipt) ⊕ Unit) :
    coefficients context mode phase power coordinate =
      ResidualMoments.radauCoefficients (vertex context mode phase 0 coordinate)
        (vertex context mode phase 1 coordinate) (vertex context mode phase 2 coordinate) power := by
  cases coordinate with
  | inl i =>
    simpa only [coefficients, vertex, Sum.elim_inl, PhysicalWords.wordQ_cast] using
      PhysicalReconstruction.original_radau receipt mode phase 0 (shapeIndex context i) power method
  | inr i =>
    simpa only [coefficients, vertex, Sum.elim_inr, PhysicalCoefficients.eta, PhysicalWords.wordQ_cast] using
      PhysicalReconstruction.original_radau receipt mode phase 2 0 power method

theorem euler_sample {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (method : receipt.method = .BackwardEuler) (theta : ℝ) :
    sample context mode phase theta =
      (1 - theta) • vertex context mode phase 0 + theta • vertex context mode phase 1 := by
  funext coordinate
  have values : (fun power => coefficients context mode phase power coordinate) =
      ResidualMoments.eulerCoefficients (vertex context mode phase 0 coordinate)
        (vertex context mode phase 1 coordinate) :=
    funext (fun power => euler_coefficients context mode phase method power coordinate)
  change ResidualMoments.path _ theta = _
  rw [values]
  exact ResidualMoments.euler_path _ _ theta

theorem radau_sample {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (method : receipt.method = .RadauIIA) (theta : ℝ) (coordinate : Fin (count receipt) ⊕ Unit) :
    sample context mode phase theta coordinate =
      Temporal.quadratic (vertex context mode phase 0 coordinate)
        (vertex context mode phase 1 coordinate) (vertex context mode phase 2 coordinate) theta := by
  have values : (fun power => coefficients context mode phase power coordinate) =
      ResidualMoments.radauCoefficients (vertex context mode phase 0 coordinate)
        (vertex context mode phase 1 coordinate) (vertex context mode phase 2 coordinate) :=
    funext (fun power => radau_coefficients context mode phase method power coordinate)
  change ResidualMoments.path _ theta = _
  rw [values]
  exact ResidualMoments.radau_path _ _ _ theta

theorem euler_endpoints {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (method : receipt.method = .BackwardEuler) :
    sample context mode phase 0 = vertex context mode phase 0 ∧
      sample context mode phase 1 = vertex context mode phase 1 := by
  constructor <;> rw [euler_sample context mode phase method] <;> simp

theorem radau_nodes {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (method : receipt.method = .RadauIIA) :
    sample context mode phase 0 = vertex context mode phase 0 ∧
      sample context mode phase (1/3) = vertex context mode phase 1 ∧
        sample context mode phase 1 = vertex context mode phase 2 := by
  repeat' constructor
  all_goals funext coordinate
  all_goals rw [radau_sample context mode phase method]
  all_goals norm_num [Temporal.quadratic]

private theorem real_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    realPolynomial (∑ i ∈ s, f i) = ∑ i ∈ s, realPolynomial (f i) := by
  ext j
  simp [realPolynomial]

private theorem real_smul (a : ℚ) (P : Polynomial ℚ) :
    realPolynomial (a • P) = (a : ℝ) • realPolynomial P := by
  ext j
  simp [realPolynomial, Polynomial.coeff_smul]

private theorem sum_active {receipt : Receipt} {inputs : residual.assembly.Inputs}
    {E : Type*} [AddCommMonoid E] (context : SetupContext receipt inputs) (term : Fin 8 → E) :
    (∑ i : Fin 8, if i.val < count receipt then term i else 0) =
      ∑ i : Fin (count receipt), term (shapeIndex context i) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => shapeIndex context i)
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact i.isLt
  · intro i _ j _ same
    exact Fin.ext (congrArg (fun index : Fin 8 => index.val) same)
  · intro j inside
    refine ⟨⟨j.val, (Finset.mem_filter.mp inside).2⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro i _
    rfl

theorem coefficient_polynomial {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    realPolynomial (PhysicalReconstruction.w receipt (visit mode phase) power).polynomial =
      FiniteObservation.polynomial (coefficients context mode phase power ∘ Sum.inl) := by
  change realPolynomial (PhysicalCoefficients.w receipt
    (ReconstructionPrefix.mode (visit mode phase)) (ReconstructionPrefix.phase (visit mode phase)) power).polynomial = _
  rw [visit_mode, visit_phase]
  change realPolynomial (∑ i : Fin 8, PhysicalCoefficients.activeAmplitude receipt mode phase 0 power i •
    (Navier.FreeSurfaceResponse.poloidal i).polynomial) = _
  rw [real_sum]
  have term (i : Fin 8) :
      realPolynomial (PhysicalCoefficients.activeAmplitude receipt mode phase 0 power i •
        (Navier.FreeSurfaceResponse.poloidal i).polynomial) =
        if i.val < count receipt then (PhysicalCoefficients.amplitude receipt mode phase 0 i power : ℝ) •
          realPolynomial (Navier.FreeSurfaceResponse.poloidal i).polynomial else 0 := by
    rw [real_smul]
    unfold PhysicalCoefficients.activeAmplitude ReconstructionAssembly.shapeCount count
    split_ifs <;> simp_all
  simp_rw [term]
  rw [sum_active context]
  simp only [FiniteObservation.polynomial, coefficients, Function.comp_apply, Sum.elim_inl]
  apply Finset.sum_congr rfl
  intro i _
  rw [basis_contact context i]

private theorem polynomial_add {n : ℕ} (x y : Fin n → ℝ) :
    FiniteObservation.polynomial (x + y) =
      FiniteObservation.polynomial x + FiniteObservation.polynomial y := by
  simp [FiniteObservation.polynomial, add_smul, Finset.sum_add_distrib]

private theorem polynomial_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    FiniteObservation.polynomial (a • x) = a • FiniteObservation.polynomial x := by
  simp [FiniteObservation.polynomial, Finset.smul_sum, smul_smul]

private theorem polynomial_zero (n : ℕ) :
    FiniteObservation.polynomial (0 : Fin n → ℝ) = 0 := by
  simp [FiniteObservation.polynomial]

private theorem state_path (n : ℕ) (c : Fin 3 → State n) (theta : ℝ) :
    (fun coordinate => ResidualMoments.path (fun power => c power coordinate) theta) =
      c 0 + theta • c 1 + theta ^ 2 • c 2 := by
  funext coordinate
  simp [ResidualMoments.path, Fin.sum_univ_three]

private theorem polynomial_path {n : ℕ} (c : Fin 3 → State n) (theta : ℝ) :
    FiniteObservation.polynomial
        ((fun coordinate => ResidualMoments.path (fun power => c power coordinate) theta) ∘ Sum.inl) =
      ∑ power : Fin 3, theta ^ power.val • FiniteObservation.polynomial (c power ∘ Sum.inl) := by
  rw [state_path]
  change FiniteObservation.polynomial ((c 0 ∘ Sum.inl) + theta • (c 1 ∘ Sum.inl) +
    theta ^ 2 • (c 2 ∘ Sum.inl)) = _
  rw [polynomial_add, polynomial_add, polynomial_smul, polynomial_smul]
  simp [Fin.sum_univ_three]

theorem sample_polynomial {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (theta : ℝ) :
    FiniteObservation.polynomial (sample context mode phase theta ∘ Sum.inl) =
      ∑ power : Fin 3, theta ^ power.val •
        realPolynomial (PhysicalReconstruction.w receipt (visit mode phase) power).polynomial := by
  change FiniteObservation.polynomial
    ((fun coordinate => ResidualMoments.path
      (fun power => coefficients context mode phase power coordinate) theta) ∘ Sum.inl) = _
  rw [polynomial_path]
  simp_rw [coefficient_polynomial context]

theorem rate_coefficient_polynomial {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    FiniteObservation.polynomial (rateCoefficients context mode phase power ∘ Sum.inl) =
      realPolynomial (PhysicalReconstruction.wRate receipt (visit mode phase) power).polynomial := by
  rw [PhysicalReconstruction.wRate, PhysicalRates.rate_polynomial]
  fin_cases power
  · change FiniteObservation.polynomial
      ((duration receipt)⁻¹ • (coefficients context mode phase 1 ∘ Sum.inl)) = _
    rw [polynomial_smul, ← coefficient_polynomial context]
    simp [PhysicalRates.ratePolynomial, real_smul, duration]
  · change FiniteObservation.polynomial
      ((2 / duration receipt) • (coefficients context mode phase 2 ∘ Sum.inl)) = _
    rw [polynomial_smul, ← coefficient_polynomial context]
    simp [PhysicalRates.ratePolynomial, real_smul, duration]
  · change FiniteObservation.polynomial (0 : Fin (count receipt) → ℝ) = _
    simp [polynomial_zero, PhysicalRates.ratePolynomial, realPolynomial]

theorem rate_polynomial {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (theta : ℝ) :
    FiniteObservation.polynomial (sampleRate context mode phase theta ∘ Sum.inl) =
      ∑ power : Fin 3, theta ^ power.val •
        realPolynomial (PhysicalReconstruction.wRate receipt (visit mode phase) power).polynomial := by
  change FiniteObservation.polynomial
    ((fun coordinate => ResidualMoments.path
      (fun power => rateCoefficients context mode phase power coordinate) theta) ∘ Sum.inl) = _
  rw [polynomial_path]
  simp_rw [rate_coefficient_polynomial context]

def sourceJet (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (point : Point)
    (derivative : ℕ) : ℝ :=
  ∑ power : Fin 3, point.theta ^ power.val *
    (realPolynomial (Polynomial.derivative^[derivative]
      (PhysicalReconstruction.w receipt (visit mode phase) power).polynomial)).eval point.depth

def sourceRateJet (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (point : Point)
    (derivative : ℕ) : ℝ :=
  ∑ power : Fin 3, point.theta ^ power.val *
    (realPolynomial (Polynomial.derivative^[derivative]
      (PhysicalReconstruction.wRate receipt (visit mode phase) power).polynomial)).eval point.depth

theorem source_jet_contact {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point)
    (derivative : ℕ) :
    sourceJet receipt mode phase point derivative =
      (Polynomial.derivative^[derivative]
        (FiniteObservation.polynomial (sample context mode phase point.theta ∘ Sum.inl))).eval point.depth := by
  rw [sample_polynomial]
  simp [sourceJet, realPolynomial, Polynomial.iterate_derivative_sum,
    Polynomial.iterate_derivative_smul, Polynomial.eval_finsetSum, smul_eq_mul]

theorem source_rate_jet_contact {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point)
    (derivative : ℕ) :
    sourceRateJet receipt mode phase point derivative =
      (Polynomial.derivative^[derivative]
        (FiniteObservation.polynomial (sampleRate context mode phase point.theta ∘ Sum.inl))).eval point.depth := by
  rw [rate_polynomial]
  simp [sourceRateJet, realPolynomial, Polynomial.iterate_derivative_sum,
    Polynomial.iterate_derivative_smul, Polynomial.eval_finsetSum, smul_eq_mul]

theorem source_rate_slope_commutes (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (power : Fin 3) :
    (PhysicalReconstruction.wRate receipt (visit mode phase) power).polynomial.derivative =
      PhysicalRates.ratePolynomial (PhysicalInputs.durationQ receipt)
        (fun j => (PhysicalReconstruction.w receipt (visit mode phase) j).polynomial.derivative) power := by
  rw [PhysicalReconstruction.wRate, PhysicalRates.rate_polynomial, PhysicalRates.rate_spatial_derivative]

theorem source_slope_contact {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point) :
    sourceJet receipt mode phase point 1 =
      FiniteObservation.slopeRow (count receipt) point.depth (sample context mode phase point.theta) := by
  rw [source_jet_contact context, FiniteObservation.slopeRow_eq]
  rfl

theorem source_third_contact {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point) :
    sourceJet receipt mode phase point 3 =
      FiniteObservation.thirdRow (count receipt) point.depth (sample context mode phase point.theta) := by
  rw [source_jet_contact context, FiniteObservation.thirdRow_eq]
  rfl

theorem source_rate_slope_contact {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point) :
    sourceRateJet receipt mode phase point 1 =
      FiniteObservation.slopeRow (count receipt) point.depth (sampleRate context mode phase point.theta) := by
  rw [source_rate_jet_contact context, FiniteObservation.slopeRow_eq]
  rfl

theorem source_slope_physical_derivative {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point) :
    HasDerivAt (fun time => FiniteObservation.slopeRow (count receipt) point.depth
        (physicalPath context mode phase time))
      (sourceRateJet receipt mode phase point 1) (duration receipt * point.theta) := by
  have derivative := physical_derivative context mode phase (duration receipt * point.theta)
  have clock : (duration receipt * point.theta) / duration receipt = point.theta := by
    field_simp [(duration_positive context).ne']
  rw [clock] at derivative
  rw [source_rate_slope_contact context]
  have coordinate := hasDerivAt_pi.mp derivative
  change HasDerivAt (fun time => ∑ i, FiniteObservation.slopeCoefficients (count receipt) point.depth i *
      physicalPath context mode phase time i)
    (∑ i, FiniteObservation.slopeCoefficients (count receipt) point.depth i *
      sampleRate context mode phase point.theta i) (duration receipt * point.theta)
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (coordinate i).const_mul (FiniteObservation.slopeCoefficients (count receipt) point.depth i))

def storageJet {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (_context : SetupContext receipt inputs) (base : residual.Workspace) (point : Point)
    (derivative : ℕ) (rate : Bool) : ℝ :=
  ∑ power : Fin 3, point.theta ^ power.val *
    (realPolynomial ((if rate then (PhysicalInputs.basisScaleQ inputs * PhysicalInputs.durationQ receipt)⁻¹
      else (PhysicalInputs.basisScaleQ inputs)⁻¹) •
        ResidualAssemblyPolynomial.coefficientPolynomial base.w power.val derivative rate)).eval point.depth

theorem emitted_value_jet {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (base : residual.Workspace)
    (complete : ReconstructionPrefix.Completed receipt inputs (visit mode phase) base)
    (point : Point) (derivative : ℕ) :
    storageJet context base point derivative false = sourceJet receipt mode phase point derivative := by
  simp only [storageJet, Bool.false_eq_true, ↓reduceIte, sourceJet]
  apply Finset.sum_congr rfl
  intro power _
  rw [PhysicalReconstruction.w_spatial_normalized context complete]

theorem emitted_rate_jet {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (base : residual.Workspace)
    (complete : ReconstructionPrefix.Completed receipt inputs (visit mode phase) base)
    (point : Point) (derivative : ℕ) :
    storageJet context base point derivative true = sourceRateJet receipt mode phase point derivative := by
  simp only [storageJet, ↓reduceIte, sourceRateJet]
  apply Finset.sum_congr rfl
  intro power _
  rw [PhysicalReconstruction.w_rate_normalized context complete]

theorem sample_valueL2 {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (theta : ℝ) :
    FiniteGram.evaluationLinear (FiniteObservation.polynomial
        (sample context mode phase theta ∘ Sum.inl)) =
      ResidualMoments.path
        (fun power => (PhysicalReconstruction.w receipt (visit mode phase) power).profile.valueL2) theta := by
  rw [sample_polynomial, map_sum]
  simp only [map_smul, ← FiniteGram.value_evaluation, ResidualMoments.path]

theorem rate_valueL2 {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (theta : ℝ) :
    FiniteGram.evaluationLinear (FiniteObservation.polynomial
        (sampleRate context mode phase theta ∘ Sum.inl)) =
      ResidualMoments.path
        (fun power => (PhysicalReconstruction.wRate receipt (visit mode phase) power).profile.valueL2) theta := by
  rw [rate_polynomial, map_sum]
  simp only [map_smul, ← FiniteGram.value_evaluation, ResidualMoments.path]

theorem original_valueL2_derivative {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point) :
    HasDerivAt (fun time => FiniteGram.evaluationLinear (FiniteObservation.polynomial
        (physicalPath context mode phase time ∘ Sum.inl)))
      (FiniteGram.evaluationLinear (FiniteObservation.polynomial
        (sampleRate context mode phase point.theta ∘ Sum.inl))) (duration receipt * point.theta) := by
  have derivative := PhysicalReconstruction.w_physical_rate context (visit mode phase)
    (duration receipt * point.theta)
  have clock : (duration receipt * point.theta) / (PhysicalInputs.durationQ receipt : ℝ) = point.theta := by
    change (duration receipt * point.theta) / duration receipt = point.theta
    field_simp [(duration_positive context).ne']
  rw [clock] at derivative
  simpa only [physicalPath, sample_valueL2, rate_valueL2, duration] using derivative

def storedPressure {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : Point) : PhaseVector :=
  PressureTransfer.phasePressure (parameters context) (responseBand.frequency mode)
    (WithLp.toLp 2 (fun phase => sourceJet receipt mode phase point 1))
    (WithLp.toLp 2 (fun phase => sourceJet receipt mode phase point 3))
    (WithLp.toLp 2 (fun phase => sourceRateJet receipt mode phase point 1))

def storedNormalStress {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : Point) : PhaseVector :=
  PressureTransfer.phaseNormalStress (parameters context) (responseBand.frequency mode)
    (WithLp.toLp 2 (fun phase => sourceJet receipt mode phase point 1))
    (WithLp.toLp 2 (fun phase => sourceJet receipt mode phase point 3))
    (WithLp.toLp 2 (fun phase => sourceRateJet receipt mode phase point 1))

def defect {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point) :
    State (count receipt) :=
  rateDefect (parameters context) (responseBand.frequency mode) (load receipt mode point.theta) phase
    (sample context mode phase point.theta) (sampleRate context mode phase point.theta)

private theorem slope_vector {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : Point) :
    WithLp.toLp 2 (fun phase => sourceJet receipt mode phase point 1) =
      FiniteObservation.phaseSlope point.depth (fun phase => sample context mode phase point.theta) := by
  apply PiLp.ext
  intro phase
  exact source_slope_contact context mode phase point

private theorem third_vector {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : Point) :
    WithLp.toLp 2 (fun phase => sourceJet receipt mode phase point 3) =
      FiniteObservation.phaseThird point.depth (fun phase => sample context mode phase point.theta) := by
  apply PiLp.ext
  intro phase
  exact source_third_contact context mode phase point

private theorem rate_vector {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : Point) :
    WithLp.toLp 2 (fun phase => sourceRateJet receipt mode phase point 1) =
      FiniteObservation.phaseSlope point.depth (fun phase => sampleRate context mode phase point.theta) := by
  apply PiLp.ext
  intro phase
  exact source_rate_slope_contact context mode phase point

theorem stored_pressure_correction {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : Point) :
    storedPressure context mode point = WithLp.toLp 2 (fun phase =>
      FiniteObservation.pressure (parameters context) (responseBand.frequency mode) (count receipt) point.depth
        (load receipt mode point.theta) phase
          (PhysicalScaling.scale (parameters context) (responseBand.frequency mode)
            (sample context mode phase point.theta)) -
        (FiniteGram.relativeSquare (parameters context) (responseBand.frequency mode))⁻¹ *
          FiniteObservation.slopeRow (count receipt) point.depth (defect context mode phase point)) := by
  rw [storedPressure, slope_vector context, third_vector context, rate_vector context]
  exact raw_pressure_correction _ _ _ _ _ _

theorem stored_normalStress_correction {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (point : Point) :
    storedNormalStress context mode point = WithLp.toLp 2 (fun phase =>
      FiniteObservation.normalStress (parameters context) (responseBand.frequency mode) (count receipt) point.depth
        (load receipt mode point.theta) phase
          (PhysicalScaling.scale (parameters context) (responseBand.frequency mode)
            (sample context mode phase point.theta)) +
        (FiniteGram.relativeSquare (parameters context) (responseBand.frequency mode))⁻¹ *
          FiniteObservation.slopeRow (count receipt) point.depth (defect context mode phase point)) := by
  rw [storedNormalStress, slope_vector context, third_vector context, rate_vector context]
  exact raw_normalStress_correction _ _ _ _ _ _

theorem original_cartesian_force {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (point : Point)
    (i : Fin (count receipt)) :
    OriginalLoad.physical (parameters context) (responseBand.frequency mode) (load receipt mode point.theta)
        (Reconstruction.phaseVelocity (parameters context) (responseBand.frequency mode)
          (IntegratedLegendre.basis (count receipt) i).profile Reconstruction.zeroProfile.profile phase) =
      PhysicalScaling.force (parameters context) (responseBand.frequency mode) (count receipt)
        (load receipt mode point.theta) phase i :=
  PhysicalScaling.original_force _ _ _ _ _ _

def packet (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    NavierFreeSurfaceResponseSource.free_surface.response.words.RowWords :=
  Navier.FreeSurfaceResponseSource.Capture.captured receipt mode phase 0#usize .Kinematic

theorem actual_capture (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
        (Navier.FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (Navier.FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
      ok (some (packet receipt mode phase)) := by
  apply Navier.FreeSurfaceResponseSource.Capture.receipt_call
  · cases receipt.method <;> decide
  · trivial

def project {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (data : Reconstruction.Coefficients) (phase : Fin 2) :
    State (count receipt) :=
  Sum.elim (fun i => data ⟨i.val, by
    exact lt_trans (show i.val < 8 from (shapeIndex context i).isLt) (by decide)⟩ phase)
    (fun _ => data 16 phase)

private theorem vertex_data {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (stage : Fin 3) :
    vertex context mode phase stage = project context
      (Navier.FreeSurfaceResponseSource.Data.originalCoefficients
        (ReconstructionSelections.candidate receipt mode stage)) phase := by
  funext coordinate
  cases coordinate with
  | inl i =>
    have active : i.val < 8 := (shapeIndex context i).isLt
    simp only [vertex, project, Sum.elim_inl, PhysicalCoefficients.wordQ,
      ResidualWords.rationalWord_cast, ReconstructionAssembly.originalWord,
      ReconstructionSelections.coefficientWord, ↓reduceIte,
      Navier.FreeSurfaceResponseSource.Data.originalCoefficients, dif_pos active]
    rfl
  | inr i =>
    simp only [vertex, project, Sum.elim_inr, PhysicalCoefficients.wordQ,
      ResidualWords.rationalWord_cast, ReconstructionAssembly.originalWord,
      ReconstructionSelections.coefficientWord, ↓reduceIte,
      Navier.FreeSurfaceResponseSource.Data.originalCoefficients]
    rfl

theorem captured_start {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) :
    vertex context mode phase 0 = project context
      (Navier.FreeSurfaceResponseSource.Data.old (packet receipt mode phase) phase) phase := by
  rw [vertex_data, packet, Navier.FreeSurfaceResponseSource.Data.old_captured]
  funext coordinate
  cases coordinate <;>
    simp [project, Reconstruction.phaseCoefficients, ReconstructionSelections.candidate] <;> rfl

theorem captured_stage {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2) (stage : Fin 2)
    (active : stage.val < Navier.FreeSurfaceResponseSource.Capture.stageCount receipt.method) :
    vertex context mode phase ⟨stage.val + 1, by have := stage.isLt; omega⟩ = project context
      (Navier.FreeSurfaceResponseSource.Data.stage (packet receipt mode phase) phase stage) phase := by
  rw [vertex_data, packet, Navier.FreeSurfaceResponseSource.Data.stage_captured _ _ _ _ _ _ active]
  fin_cases stage
  all_goals funext coordinate
  all_goals cases coordinate <;>
    simp [project, Reconstruction.phaseCoefficients, ReconstructionSelections.candidate] <;> rfl

private theorem endpoint_data (receipt : Receipt) (mode : Fin 3) (last : Bool) :
    PhysicalLoad.endpoint receipt last mode =
      if last then Navier.FreeSurfaceResponseSource.Data.originalLoad
        (Navier.FreeSurfaceResponseSource.Capture.arrayAt receipt.end_load mode)
      else Navier.FreeSurfaceResponseSource.Data.originalLoad
        (Navier.FreeSurfaceResponseSource.Capture.arrayAt receipt.start_load mode) := by
  cases last
  all_goals apply congrArg₂ OriginalLoad.Load.mk
  all_goals first
    | (apply PiLp.ext; intro phase; rfl)
    | (funext axis; apply PiLp.ext; intro phase; rfl)

theorem captured_load (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (theta : ℝ) :
    load receipt mode theta = OriginalLoad.affine
      (Navier.FreeSurfaceResponseSource.Data.capturedLoad (packet receipt mode phase) 0)
      (Navier.FreeSurfaceResponseSource.Data.capturedLoad (packet receipt mode phase) 1) theta := by
  simp [load, endpoint_data, packet, Navier.FreeSurfaceResponseSource.Data.load_captured]

theorem captured_frequency (receipt : Receipt) (mode : Fin 3) (phase axis : Fin 2) :
    (Navier.FreeSurfaceResponseSource.Capture.arrayAt (packet receipt mode phase).integer_wave axis).val =
      (responseBand.frequency mode).wavevector axis :=
  Navier.FreeSurfaceResponseSource.Data.captured_wave receipt mode phase 0#usize .Kinematic axis

namespace Examples

def old : Fin 2 → ℝ := ![1,2]
def next : Fin 2 → ℝ := ![3,6]
def changed : Fin 2 → ℝ := ![5,10]
def first : Fin 2 → ℝ := ![0,1]
def last : Fin 2 → ℝ := ![3,5]

def state (a : ℝ) : State 2 := Sum.elim ![a,0] (fun _ => 0)

def beValue (finish : Fin 2 → ℝ) (theta : ℝ) (phase : Fin 2) : State 2 :=
  state (ResidualMoments.path (ResidualMoments.eulerCoefficients (old phase) (finish phase)) theta)

def beRate (finish : Fin 2 → ℝ) (theta : ℝ) (phase : Fin 2) : State 2 :=
  state (ResidualMoments.path
    (ResidualMoments.rateCoefficients 2 (ResidualMoments.eulerCoefficients (old phase) (finish phase))) theta)

theorem backward_euler_endpoints_and_rate (phase : Fin 2) :
    beValue next 0 phase = state (old phase) ∧ beValue next 1 phase = state (next phase) ∧
      beRate next 0 phase = state ((![(1 : ℝ),2] : Fin 2 → ℝ) phase) ∧
        beRate next 1 phase = state ((![(1 : ℝ),2] : Fin 2 → ℝ) phase) := by
  fin_cases phase
  all_goals norm_num [beValue, beRate, ResidualMoments.path, ResidualMoments.eulerCoefficients,
    ResidualMoments.rateCoefficients, old, next, Fin.sum_univ_three, Matrix.cons_val_two]

theorem radau_nodes_and_physical_rates (phase : Fin 2) :
    ResidualMoments.path (ResidualMoments.radauCoefficients (old phase) (first phase) (last phase)) 0 = old phase ∧
    ResidualMoments.path (ResidualMoments.radauCoefficients (old phase) (first phase) (last phase)) (1/3) = first phase ∧
    ResidualMoments.path (ResidualMoments.radauCoefficients (old phase) (first phase) (last phase)) 1 = last phase ∧
    ResidualMoments.path (ResidualMoments.rateCoefficients 2
      (ResidualMoments.radauCoefficients (old phase) (first phase) (last phase))) (0/2) =
        (![-11/4,-3] : Fin 2 → ℝ) phase ∧
    ResidualMoments.path (ResidualMoments.rateCoefficients 2
      (ResidualMoments.radauCoefficients (old phase) (first phase) (last phase))) ((2/3)/2) =
        (![-1/4,0] : Fin 2 → ℝ) phase ∧
    ResidualMoments.path (ResidualMoments.rateCoefficients 2
      (ResidualMoments.radauCoefficients (old phase) (first phase) (last phase))) (2/2) =
        (![19/4,6] : Fin 2 → ℝ) phase := by
  fin_cases phase
  all_goals norm_num [ResidualMoments.path, ResidualMoments.radauCoefficients,
    ResidualMoments.rateCoefficients, old, first, last, Fin.sum_univ_three, Matrix.cons_val_two]

theorem same_point_distinct_polynomial_rates :
    beValue next 0 = beValue changed 0 ∧
      (fun phase => beRate changed 0 phase (Sum.inl 0) - beRate next 0 phase (Sum.inl 0)) =
        (![1,2] : Fin 2 → ℝ) := by
  constructor
  · funext phase
    simp [beValue, ResidualMoments.path, ResidualMoments.eulerCoefficients, Fin.sum_univ_three]
  · funext phase
    fin_cases phase
    all_goals norm_num [beRate, state, ResidualMoments.path, ResidualMoments.rateCoefficients,
      ResidualMoments.eulerCoefficients, old, next, changed, Fin.sum_univ_three]

theorem nonunit_pressure_rate_difference :
    rawPressure PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction (1/2)
        (beValue next 0) (beRate changed 0) -
      rawPressure PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction (1/2)
        (beValue next 0) (beRate next 0) = WithLp.toLp 2 (![-3/200,-3/100] : Fin 2 → ℝ) := by
  rw [(same_state_unequal_rates PhysicalScaling.Examples.parameters
    PhysicalScaling.Examples.direction (1/2) (beValue next 0) (beRate next 0) (beRate changed 0)).1]
  apply PiLp.ext
  intro phase
  fin_cases phase
  all_goals norm_num [FiniteObservation.slopeRow, FiniteObservation.row,
    FiniteObservation.slopeCoefficients, FiniteObservation.slope, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_two, state, beRate, ResidualMoments.path,
    ResidualMoments.rateCoefficients, ResidualMoments.eulerCoefficients, old, next, changed,
    Fin.sum_univ_three, IntegratedLegendre.basis, IntegratedLegendre.poloidal, beta0, beta1,
    realPolynomial, PhysicalScaling.Examples.parameters, PhysicalScaling.Examples.direction,
    Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare]

theorem nonunit_normalStress_rate_difference :
    rawNormalStress PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction (1/2)
        (beValue next 0) (beRate changed 0) -
      rawNormalStress PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction (1/2)
        (beValue next 0) (beRate next 0) = WithLp.toLp 2 (![3/200,3/100] : Fin 2 → ℝ) := by
  rw [(same_state_unequal_rates PhysicalScaling.Examples.parameters
    PhysicalScaling.Examples.direction (1/2) (beValue next 0) (beRate next 0) (beRate changed 0)).2,
    nonunit_pressure_rate_difference]
  apply PiLp.ext
  intro phase
  fin_cases phase <;> norm_num

theorem actual_cartesian_load_correction (point : ℝ) :
    rawPressure PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction point
      (beValue next 0) (beRate next 0) = WithLp.toLp 2 (fun phase =>
        FiniteObservation.pressure PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction 2 point
          PhysicalScaling.Examples.load phase
            (PhysicalScaling.scale PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction
              (beValue next 0 phase)) -
          (FiniteGram.relativeSquare PhysicalScaling.Examples.parameters PhysicalScaling.Examples.direction)⁻¹ *
            FiniteObservation.slopeRow 2 point (rateDefect PhysicalScaling.Examples.parameters
              PhysicalScaling.Examples.direction PhysicalScaling.Examples.load phase
                (beValue next 0 phase) (beRate next 0 phase))) :=
  raw_pressure_correction _ _ _ _ _ _

end Examples

end
end Navier.FreeSurfaceResponseResidualSource.StoredPressureObservation
