import Navier.FreeSurfaceResponseCurl.Formula
import Navier.FreeSurfaceResponseCurl.Source.Types
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic

/-! Exact values of the integer fields published by the vorticity evaluator. -/

open Aeneas Aeneas.Std NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.Semantics FreeSurfaceCellCertificate
open Navier.SourceProofs.Arithmetic
open free_surface.response.vorticity

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def coefficientDenominator (coefficient : VorticityCoefficient) : ℕ :=
  denote coefficient.denominator

def coefficientValue (coefficient : VorticityCoefficient) : ℝ :=
  (Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.denote coefficient.signed_numerator : ℝ) *
    (2 : ℝ) ^ coefficient.binary_exponent.val / (coefficientDenominator coefficient : ℝ)

def coefficientAt (mode : VorticityMode) (axis : Fin 3) (phase : Fin 2) : VorticityCoefficient :=
  if phase = 0 then entry mode.cosine axis else entry mode.sine axis

def modeCoefficient (mode : VorticityMode) (axis : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (fun phase => coefficientValue (coefficientAt mode axis phase))

structure ModeMeaning (mode : VorticityMode) (wave : Fin 2 → ℤ)
    (expected : Fin 3 → PhaseVector) : Prop where
  wave_eq : ∀ axis, (entry mode.wave axis).val = wave axis
  coefficient_eq : ∀ axis, modeCoefficient mode axis = expected axis
  denominator_pos : ∀ axis phase, 0 < coefficientDenominator (coefficientAt mode axis phase)

def catalogueNorm : Fin 3 → ℕ := ![1, 4, 5]

theorem catalogueNorm_eq (mode : Fin 3) :
    (catalogueNorm mode : ℝ) = integerWaveNorm (Navier.FreeSurfaceResponse.responseBand.frequency mode).wavevector := by
  rw [integerWaveNorm, Navier.FreeSurfaceResponse.catalogue_words]
  fin_cases mode <;> norm_num [catalogueNorm, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Scale invariants of an actual modal evaluation. The point evaluator uses the
first mode's denominator and brings the other horizontal modes to that scale. -/
structure ModalChart (modes : Array VorticityMode 3#usize) : Prop where
  wave_eq : ∀ (mode : Fin 3) (axis : Fin 2),
    (entry (entry modes mode).wave axis).val = (Navier.FreeSurfaceResponse.responseBand.frequency mode).wavevector axis
  common : ∃ (horizontalUnit : ℕ) (horizontalExp verticalExp : I32),
    0 < horizontalUnit ∧ ∀ (mode axis : Fin 3) (phase : Fin 2),
      let coefficient := coefficientAt (entry modes mode) axis phase
      coefficientDenominator coefficient = (if axis = 2 then 2520 else horizontalUnit * catalogueNorm mode) ∧
        coefficient.binary_exponent = (if axis = 2 then verticalExp else horizontalExp)

end
end Navier.FreeSurfaceResponseCurl.Source
