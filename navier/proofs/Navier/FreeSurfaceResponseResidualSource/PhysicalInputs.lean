import Navier.FreeSurfaceResponseResidualSource.TraversalContext
import Navier.FreeSurfaceResponse.ResidualWords

/-! Original physical scalars authenticated by initialized Admission and actual
Setup. The stored duration is its original word, independently of clock gaps. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalInputs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual TraversalContext
open Navier.FreeSurfaceResponse

def scaleQ (inputs : assembly.Inputs) : ℚ := (2 : ℚ)^inputs.fractional_bits.val
def basisScaleQ (inputs : assembly.Inputs) : ℚ := 5040 * scaleQ inputs
def durationQ (receipt : Receipt) : ℚ := ResidualWords.rationalWord receipt.duration.bits.val

theorem scaleQ_positive (inputs : assembly.Inputs) : 0 < scaleQ inputs := by
  exact pow_pos (by norm_num) _

theorem basisScaleQ_positive (inputs : assembly.Inputs) : 0 < basisScaleQ inputs :=
  mul_pos (by norm_num) (scaleQ_positive inputs)

theorem original_input_values {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) (index : Fin 7) :
    (FactorAssembly.inputValue inputs ⟨index.val, by have := index.isLt; omega⟩ : ℚ) / scaleQ inputs =
      ResidualWords.rationalWord
        (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩).val := by
  obtain ⟨admitted, prepared, history, called, installed⟩ := context
  obtain ⟨bits, _, fractional, _, values⟩ := SetupInputs.original_input_values receipt admitted prepared history called
  rw [← installed]
  simpa only [scaleQ, fractional, FactorAssembly.inputValue, FactorAssembly.inputRegister,
    FactorAssembly.arrayAt, OwnerInputs.slot, OwnerWords.arrayAt, Initialization.entry] using values index

theorem original_scale {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) :
    (FactorAssembly.inputValue inputs 7 : ℚ) = scaleQ inputs := by
  obtain ⟨admitted, prepared, history, called, installed⟩ := context
  obtain ⟨bits, _, fractional, scale, _⟩ := SetupInputs.original_input_values receipt admitted prepared history called
  rw [← installed]
  have exact_scale : FactorAssembly.inputValue prepared.workspace.inputs 7 = 2^bits.val := scale
  simp only [scaleQ, fractional, exact_scale, Nat.cast_pow, Nat.cast_ofNat]

theorem input_positive {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) (index : Fin 7) :
    0 < (FactorAssembly.inputValue inputs ⟨index.val, by have := index.isLt; omega⟩ : ℚ) := by
  have values := original_input_values context index
  have positive : 0 < ResidualWords.rationalWord
      (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩).val := by
    obtain ⟨admitted, prepared, history, _, _⟩ := context
    obtain ⟨_, _, words⟩ := AdmissionPrefix.complete_words receipt admitted history
    obtain ⟨_, _, _, accepted, _⟩ := words ⟨index.val, by have := index.isLt; omega⟩
    exact (accepted (by change index.val < 7; exact index.isLt)).2
  rw [← values] at positive
  exact (div_pos_iff_of_pos_right (scaleQ_positive inputs)).mp positive

theorem duration_positive {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) : 0 < durationQ receipt := by
  obtain ⟨admitted, prepared, history, _, _⟩ := context
  exact (AdmissionPrefix.complete_duration receipt admitted history).2

theorem duration_original {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) :
    (FactorAssembly.inputValue inputs 6 : ℚ) / scaleQ inputs = durationQ receipt := by
  have value := original_input_values context ⟨6, by decide⟩
  have same : (⟨(⟨6, by decide⟩ : Fin 7).val, by decide⟩ : Fin 8) = 6 := by decide
  simpa only [same, OriginalWords.duration_word, durationQ] using value

def parameterWords (receipt : Receipt) (inputs : assembly.Inputs)
    (context : SetupContext receipt inputs) : ParameterWords where
  bits := fun index => (OwnerWords.arrayAt receipt.operator.«parameters».bits index).val
  admitted := by
    intro index
    obtain ⟨admitted, prepared, history, _, _⟩ := context
    exact AdmissionPrefix.complete_parameters receipt admitted history index

def rationalParameters (receipt : Receipt) (inputs : assembly.Inputs)
    (context : SetupContext receipt inputs) : ResidualPolynomial.RationalParameters :=
  ResidualWords.rationalParameters (parameterWords receipt inputs context)

theorem parameters_original (receipt : Receipt) (inputs : assembly.Inputs)
    (context : SetupContext receipt inputs) :
    (rationalParameters receipt inputs context).parameters =
      (parameterWords receipt inputs context).parameters :=
  ResidualWords.rationalParameters_original _

theorem parameter_normalization (receipt : Receipt) (inputs : assembly.Inputs)
    (context : SetupContext receipt inputs) (index : Fin 6) :
    (FactorAssembly.inputValue inputs ⟨index.val, by have := index.isLt; omega⟩ : ℚ) / scaleQ inputs =
      ResidualWords.rationalWord ((parameterWords receipt inputs context).bits index) := by
  simpa only [OriginalWords.parameter_word, parameterWords] using
    original_input_values context ⟨index.val, by have := index.isLt; omega⟩

theorem original_words_finite {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) (index : Fin 352) :
    Navier.SourceProofs.Word.exponent (OriginalWords.originalWord receipt index) < 2047 := by
  obtain ⟨admitted, prepared, history, _, _⟩ := context
  obtain ⟨_, _, words⟩ := AdmissionPrefix.complete_words receipt admitted history
  obtain ⟨part, _, decoded, _, _⟩ := words index
  exact decoded.finite

theorem duration_cast (receipt : Receipt) :
    (durationQ receipt : ℝ) = wordValue receipt.duration.bits.val :=
  ResidualWords.rationalWord_cast _

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalInputs
