import Navier.FreeSurfaceResponseResidualSource.PhysicalReconstruction
import Navier.FreeSurfaceResponseResidualSource.ChargeNormalization
import Navier.FreeSurfaceResponseResidualSource.ResidualPrefix

/-! The common-denominator scalar chart is the original admitted physical
parameter point. Every nonzero premise below is discharged by actual Setup. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyInputs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open Navier.FreeSurfaceResponse
open TraversalContext PhysicalInputs FactorNormalization

theorem nonzero {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) : NonzeroInputs inputs := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [H, scalar] using (input_positive context (0 : Fin 7)).ne'
  · simpa [U, scalar] using (input_positive context (2 : Fin 7)).ne'
  · simpa [Z, scalar] using (input_positive context (5 : Fin 7)).ne'
  · simpa [D, scalar] using (input_positive context (6 : Fin 7)).ne'
  · simpa [S, scalar, original_scale context] using (scaleQ_positive inputs).ne'

theorem scale {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) : S inputs = scaleQ inputs :=
  original_scale context

theorem basis {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) : basisScaleQ inputs = L*S inputs := by
  rw [scale context]
  rfl

theorem duration {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) : durationQ receipt = D inputs/S inputs := by
  rw [scale context]
  exact (duration_original context).symm

theorem depth {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    (rationalParameters receipt inputs context).depth = H inputs/S inputs := by
  have value := (congrFun (PhysicalReconstruction.parameters_normalized context) (0 : Fin 6)).symm
  simpa [H, scalar, ← scale context] using value

theorem density {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    (rationalParameters receipt inputs context).density = R inputs/S inputs := by
  have value := (congrFun (PhysicalReconstruction.parameters_normalized context) (1 : Fin 6)).symm
  simpa [R, scalar, ← scale context] using value

theorem viscosity {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    (rationalParameters receipt inputs context).viscosity = U inputs/S inputs := by
  have value := (congrFun (PhysicalReconstruction.parameters_normalized context) (2 : Fin 6)).symm
  simpa [U, scalar, ← scale context] using value

theorem gravity {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    (rationalParameters receipt inputs context).gravity = G inputs/S inputs := by
  have value := (congrFun (PhysicalReconstruction.parameters_normalized context) (3 : Fin 6)).symm
  simpa [G, scalar, ← scale context] using value

theorem tension {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    (rationalParameters receipt inputs context).surfaceTension = C inputs/S inputs := by
  have value := (congrFun (PhysicalReconstruction.parameters_normalized context) (4 : Fin 6)).symm
  simpa [C, scalar, ← scale context] using value

theorem fundamental {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    (rationalParameters receipt inputs context).fundamental = Z inputs/S inputs := by
  have value := (congrFun (PhysicalReconstruction.parameters_normalized context) (5 : Fin 6)).symm
  simpa [Z, scalar, ← scale context] using value

theorem catalogue_square (visit : Fin 6) :
    ((responseBand.frequency (ReconstructionPrefix.mode visit)).wavevector 0 : ℚ)^2 +
      ((responseBand.frequency (ReconstructionPrefix.mode visit)).wavevector 1 : ℚ)^2 =
        modeValue (ResidualPrefix.catalogueWord visit) := by
  fin_cases visit <;> norm_num [ReconstructionPrefix.mode, ResidualPrefix.catalogueWord, modeValue, catalogue_words]

theorem catalogue_nonzero (visit : Fin 6) : modeValue (ResidualPrefix.catalogueWord visit) ≠ 0 := by
  fin_cases visit <;> norm_num [ReconstructionPrefix.mode, ResidualPrefix.catalogueWord, modeValue]

theorem lambda {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) (visit : Fin 6) :
    (rationalParameters receipt inputs context).lambda (responseBand.frequency (ReconstructionPrefix.mode visit)) =
      modeValue (ResidualPrefix.catalogueWord visit)*Z inputs^2/S inputs^2 := by
  rw [ResidualPolynomial.RationalParameters.lambda, fundamental context, catalogue_square]
  ring

theorem poloidal_divisor_nonzero {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) (visit : Fin 6) :
    ChargeNormalization.poloidalDivisor inputs (ResidualPrefix.catalogueWord visit) ≠ 0 := by
  have nz := nonzero context
  dsimp [ChargeNormalization.poloidalDivisor, ResidualScaling.poloidalDenominator]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num [L, ResidualScaling.basisScale]) nz.duration) (catalogue_nonzero visit)) (pow_ne_zero _ nz.wavenumber))
      (pow_ne_zero _ nz.height)) (pow_ne_zero _ nz.scale)) (pow_ne_zero _ (by norm_num [P, ResidualScaling.primitiveScale]))

theorem transverse_divisor_nonzero {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    ChargeNormalization.transverseDivisor inputs ≠ 0 := by
  have nz := nonzero context
  dsimp [ChargeNormalization.transverseDivisor, ResidualScaling.transverseDenominator]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num [L, ResidualScaling.basisScale]) nz.duration) nz.height) (pow_ne_zero _ nz.scale))
      (by norm_num [P, ResidualScaling.primitiveScale])

theorem kinematic_divisor_nonzero {receipt : Receipt} {inputs : Inputs} (context : SetupContext receipt inputs) :
    ChargeNormalization.kinematicDivisor inputs ≠ 0 := by
  have nz := nonzero context
  dsimp [ChargeNormalization.kinematicDivisor, ResidualScaling.kinematicDenominator]
  exact mul_ne_zero (mul_ne_zero (by norm_num [L, ResidualScaling.basisScale]) nz.duration) nz.scale

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyInputs
