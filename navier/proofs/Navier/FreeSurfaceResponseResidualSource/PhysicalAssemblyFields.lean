import Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyStorage
import Navier.FreeSurfaceResponse.ResidualCharge

/-! Original physical profiles, affine load coefficients, and exact L2 fields.
The same receipt fixes all phases and all catalogue frequencies. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyFields

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceVertical FreeSurfaceCellCertificate FreeSurfacePolynomialDenotation
open TraversalContext PhysicalInputs FactorNormalization
open ResidualAssemblyPolynomial

def parameters (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs) : Parameters :=
  (rationalParameters receipt inputs setup).parameters

theorem parameters_original (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs) :
    parameters receipt inputs setup = (parameterWords receipt inputs setup).parameters :=
  PhysicalInputs.parameters_original receipt inputs setup

def visit (mode : Fin 3) (phase : Fin 2) : Fin 6 :=
  ⟨2*mode.val+phase.val, by have := mode.isLt; have := phase.isLt; omega⟩

theorem mode_visit (mode : Fin 3) (phase : Fin 2) : ReconstructionPrefix.mode (visit mode phase) = mode := by
  apply Fin.ext
  simp only [ReconstructionPrefix.mode, visit]
  have := phase.isLt
  omega

theorem phase_visit (mode : Fin 3) (phase : Fin 2) : ReconstructionPrefix.phase (visit mode phase) = phase := by
  apply Fin.ext
  simp only [ReconstructionPrefix.phase, visit]
  have := phase.isLt
  omega

theorem visit_self (index : Fin 6) : visit (ReconstructionPrefix.mode index) (ReconstructionPrefix.phase index) = index := by
  apply Fin.ext
  simp only [visit, ReconstructionPrefix.mode, ReconstructionPrefix.phase]
  omega

def w (receipt : Receipt) (mode : Fin 3) (power : Fin 3) (phase : Fin 2) : Profile :=
  (PhysicalReconstruction.w receipt (visit mode phase) power).profile

def potential (receipt : Receipt) (mode : Fin 3) (power : Fin 3) (phase : Fin 2) : Profile :=
  (PhysicalReconstruction.zeta receipt (visit mode phase) power).profile

def rate (receipt : Receipt) (mode : Fin 3) (power : Fin 3) (phase : Fin 2) : Profile :=
  (PhysicalReconstruction.wRate receipt (visit mode phase) power).profile

def potentialRate (receipt : Receipt) (mode : Fin 3) (power : Fin 3) (phase : Fin 2) : Profile :=
  (PhysicalReconstruction.zetaRate receipt (visit mode phase) power).profile

def height (receipt : Receipt) (mode : Fin 3) (power : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (fun phase => (PhysicalReconstruction.eta receipt (visit mode phase) power : ℝ))

def heightRate (receipt : Receipt) (mode : Fin 3) (power : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (fun phase => (PhysicalReconstruction.etaRate receipt (visit mode phase) power : ℝ))

theorem poloidal_denotes (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs)
    (index : Fin 6) (power : Fin 3) :
    rational (PhysicalAssemblyPolynomial.poloidal receipt inputs setup index power) =
      ResidualPath.poloidalFields (parameters receipt inputs setup) (responseBand.frequency (ReconstructionPrefix.mode index))
        (w receipt (ReconstructionPrefix.mode index) power) (rate receipt (ReconstructionPrefix.mode index) power)
        (height receipt (ReconstructionPrefix.mode index) power)
        (PhysicalLoad.coefficient receipt (ReconstructionPrefix.mode index) power) (ReconstructionPrefix.phase index) := by
  rw [PhysicalAssemblyPolynomial.poloidal, ResidualPolynomial.poloidal_denotes]
  simp only [Rat.cast_sub, Rat.cast_mul, ResidualPolynomial.RationalParameters.restoring_cast,
    ResidualPath.poloidalFields, PiLp.toLp_apply, w, rate, height, visit_self,
    PhysicalLoad.turned_longitudinal]
  rfl

theorem transverse_denotes (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs)
    (index : Fin 6) (power : Fin 3) :
    rational (PhysicalAssemblyPolynomial.transverse receipt inputs setup index power) =
      ResidualPath.transverseFields (parameters receipt inputs setup) (responseBand.frequency (ReconstructionPrefix.mode index))
        (potential receipt (ReconstructionPrefix.mode index) power) (potentialRate receipt (ReconstructionPrefix.mode index) power)
        (PhysicalLoad.coefficient receipt (ReconstructionPrefix.mode index) power) (ReconstructionPrefix.phase index) := by
  rw [PhysicalAssemblyPolynomial.transverse, ResidualPolynomial.transverse_denotes]
  simp only [Rat.cast_mul, ResidualPath.transverseFields, PiLp.toLp_apply, potential, potentialRate,
    visit_self, PhysicalLoad.transverse]
  rfl

theorem kinematic_denotes (receipt : Receipt) (index : Fin 6) (power : Fin 3) :
    (PhysicalAssemblyPolynomial.kinematic receipt index power : ℝ) =
      ResidualPath.kinematic (w receipt (ReconstructionPrefix.mode index) power)
        (heightRate receipt (ReconstructionPrefix.mode index) power) (ReconstructionPrefix.phase index) := by
  rw [PhysicalAssemblyPolynomial.kinematic, ResidualPolynomial.kinematic_denotes]
  simp only [ResidualPath.kinematic, PiLp.sub_apply, heightRate, w, visit_self]

theorem fp_denotes {receipt : Receipt} {inputs : Inputs} {index : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs index base)
    (complete : ResidualPrefix.Completed receipt inputs index base current 0) (power : Fin 3) :
    rational ((ChargeNormalization.poloidalDivisor inputs (ResidualPrefix.catalogueWord index))⁻¹ •
      coefficientPolynomial current.fp power.val 0 false) =
      ResidualPath.poloidalFields (parameters receipt inputs context.setup) (responseBand.frequency (ReconstructionPrefix.mode index))
        (w receipt (ReconstructionPrefix.mode index) power) (rate receipt (ReconstructionPrefix.mode index) power)
        (height receipt (ReconstructionPrefix.mode index) power)
        (PhysicalLoad.coefficient receipt (ReconstructionPrefix.mode index) power) (ReconstructionPrefix.phase index) := by
  rw [PhysicalAssemblyStorage.fp_normalized context complete]
  exact poloidal_denotes _ _ _ _ _

theorem ft_denotes {receipt : Receipt} {inputs : Inputs} {index : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs index base)
    (complete : ResidualPrefix.Completed receipt inputs index base current 1) (power : Fin 3) :
    rational ((ChargeNormalization.transverseDivisor inputs)⁻¹ • coefficientPolynomial current.ft power.val 0 false) =
      ResidualPath.transverseFields (parameters receipt inputs context.setup) (responseBand.frequency (ReconstructionPrefix.mode index))
        (potential receipt (ReconstructionPrefix.mode index) power) (potentialRate receipt (ReconstructionPrefix.mode index) power)
        (PhysicalLoad.coefficient receipt (ReconstructionPrefix.mode index) power) (ReconstructionPrefix.phase index) := by
  rw [PhysicalAssemblyStorage.ft_normalized context complete]
  exact transverse_denotes _ _ _ _ _

theorem kappa_denotes {receipt : Receipt} {inputs : Inputs} {index : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs index base)
    (complete : ResidualPrefix.Completed receipt inputs index base current 2) (power : Fin 3) :
    ((ResidualAssemblyCore.rational (ResidualAssemblyCore.readAt current.kappa power)/ChargeNormalization.kinematicDivisor inputs : ℚ) : ℝ) =
      ResidualPath.kinematic (w receipt (ReconstructionPrefix.mode index) power)
        (heightRate receipt (ReconstructionPrefix.mode index) power) (ReconstructionPrefix.phase index) := by
  rw [PhysicalAssemblyStorage.kappa_normalized context complete]
  exact kinematic_denotes _ _ _

theorem duration_cast {receipt : Receipt} {inputs : Inputs} (setup : SetupContext receipt inputs) :
    (ChargeNormalization.duration inputs : ℝ) = wordValue receipt.duration.bits.val := by
  rw [show ChargeNormalization.duration inputs = durationQ receipt from (PhysicalAssemblyInputs.duration setup).symm]
  exact PhysicalInputs.duration_cast _

theorem poloidal_weight {receipt : Receipt} {inputs : Inputs} (setup : SetupContext receipt inputs) (index : Fin 6) :
    (ChargeNormalization.poloidalWeight inputs (ResidualPrefix.catalogueWord index) : ℝ) =
      ResidualDualBound.poloidalFactor (parameters receipt inputs setup) (responseBand.frequency (ReconstructionPrefix.mode index)) := by
  have depth := PhysicalAssemblyInputs.depth setup
  have viscosity := PhysicalAssemblyInputs.viscosity setup
  have lambda := PhysicalAssemblyInputs.lambda setup index
  unfold ChargeNormalization.poloidalWeight ResidualDualBound.poloidalFactor
  rw [← lambda, ← depth, ← viscosity]
  push_cast
  rw [ResidualPolynomial.RationalParameters.lambda_cast]
  rfl

theorem transverse_weight {receipt : Receipt} {inputs : Inputs} (setup : SetupContext receipt inputs) (index : Fin 6) :
    (ChargeNormalization.transverseWeight inputs (ResidualPrefix.catalogueWord index) : ℝ) =
      ResidualDualBound.transverseFactor (parameters receipt inputs setup) (responseBand.frequency (ReconstructionPrefix.mode index)) := by
  unfold ChargeNormalization.transverseWeight ResidualDualBound.transverseFactor
  rw [← PhysicalAssemblyInputs.lambda setup index, ← PhysicalAssemblyInputs.depth setup, ← PhysicalAssemblyInputs.viscosity setup]
  push_cast
  rw [ResidualPolynomial.RationalParameters.lambda_cast]
  rfl

theorem kinematic_weight {receipt : Receipt} {inputs : Inputs} (setup : SetupContext receipt inputs) (index : Fin 6) :
    (ChargeNormalization.kinematicWeight inputs (ResidualPrefix.catalogueWord index) : ℝ) =
      (parameters receipt inputs setup).restoring (responseBand.frequency (ReconstructionPrefix.mode index)) := by
  unfold ChargeNormalization.kinematicWeight
  rw [← PhysicalAssemblyInputs.lambda setup index, ← PhysicalAssemblyInputs.density setup,
    ← PhysicalAssemblyInputs.gravity setup, ← PhysicalAssemblyInputs.tension setup]
  exact (ResidualPolynomial.RationalParameters.restoring_cast _ _)

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyFields
