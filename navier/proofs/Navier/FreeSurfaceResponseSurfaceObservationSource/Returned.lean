import Navier.FreeSurfaceResponseSurfaceObservationSource.Reconstruction
import Navier.FreeSurfaceResponseSurfaceObservationSource.Energies
import Navier.FreeSurfaceResponseSurfaceObservationSource.Evaluation

/-! The actual returned natural energies denote the same exact original-word
coefficient family used by the whole-torus analytic consumer. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Returned

open Navier.FreeSurfaceResponse CatalogueObservation
open SharedArithmetic
open free_surface.response.catalogue_observation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def coefficients (words : CatalogueObservationWords) : CatalogueObservation.Coefficients :=
  OriginalWords.coefficients (CapturedWords.rows words) (wordValue words.time.bits.val)

def fundamental (words : CatalogueObservationWords) : ℝ := OriginalWords.fundamental (CapturedWords.rows words)

def quotient (value denominator : reference.Register 96#usize) : ℝ :=
  (natDenote value : ℝ) / (natDenote denominator : ℝ)

structure EnergyMeaning (words : CatalogueObservationWords) (output : Components) : Prop where
  positive : 0 < natDenote output.energy_denominator
  fundamental_positive : 0 < fundamental words
  full : quotient output.full output.energy_denominator = energy (fundamental words) (coefficients words)
  retained : quotient output.retained output.energy_denominator =
    energy (fundamental words) (retain (CapturedWords.selected words.mask) (coefficients words))
  omitted : quotient output.omitted output.energy_denominator =
    energy (fundamental words) (CatalogueObservation.omitted (CapturedWords.selected words.mask) (coefficients words))
  partition : natDenote output.full = natDenote output.retained + natDenote output.omitted

theorem energies_successful (words : CatalogueObservationWords) (inputs : kernel.Inputs)
    (admitted : Admission.Meaning words inputs) (output : Components)
    (reconstructed : Reconstruction.Meaning words output.heights output.height_denominator)
    (actual : kernel.energies inputs output.heights output.height_denominator words.mask =
      ok (.Ok (Evaluation.energyTerms output))) : EnergyMeaning words output := by
  have generated := Energies.successful inputs output.heights output.height_denominator words.mask
    (Evaluation.energyTerms output) actual
  have fullValue : natDenote output.full = EnergyValues.selected (fun _ => true)
      (natDenote inputs.k0) output.heights := generated.full_value
  have retainedValue : natDenote output.retained = EnergyValues.selected (CapturedWords.selected words.mask)
      (natDenote inputs.k0) output.heights := generated.retained_value
  have omittedValue : natDenote output.omitted = EnergyValues.selected (fun mode => !(CapturedWords.selected words.mask mode))
      (natDenote inputs.k0) output.heights := generated.omitted_value
  have scalePositive : 0 < (natDenote inputs.scale : ℝ) := by
    rw [admitted.scale_exact]
    positivity
  have heightPositive : 0 < (natDenote output.height_denominator : ℝ) := by
    exact_mod_cast reconstructed.positive
  have scaleExact : (natDenote inputs.scale : ℝ) = WordMeaning.scale inputs.fractional_bits := by
    rw [admitted.scale_exact]
    push_cast
    rfl
  have k0Exact : (natDenote inputs.k0 : ℝ) / (natDenote inputs.scale : ℝ) = fundamental words := by
    rw [scaleExact,admitted.k0_exact]
    exact mul_div_cancel_left₀ _ (WordMeaning.scale_positive _).ne'
  have denominatorExact : (natDenote output.energy_denominator : ℝ) =
      ((natDenote inputs.scale : ℝ) * (natDenote output.height_denominator : ℝ))^2 := by
    exact_mod_cast generated.denominator_value
  have heightExact : ∀ mode phase, EnergyValues.numerator output.heights mode phase /
      (natDenote output.height_denominator : ℝ) = coefficients words mode phase := reconstructed.heights
  have full := EnergyValues.full_quotient (natDenote inputs.k0) output.heights _ _
    scalePositive heightPositive (coefficients words) heightExact
  have retained := EnergyValues.selected_quotient (CapturedWords.selected words.mask)
    (natDenote inputs.k0) output.heights _ _ scalePositive heightPositive (coefficients words) heightExact
  have omitted := EnergyValues.omitted_quotient (CapturedWords.selected words.mask)
    (natDenote inputs.k0) output.heights _ _ scalePositive heightPositive (coefficients words) heightExact
  rw [k0Exact] at full retained omitted
  refine ⟨generated.denominator_positive,admitted.k0_positive,?_,?_,?_,?_⟩
  · unfold quotient
    rw [denominatorExact,fullValue]
    exact full
  · unfold quotient
    rw [denominatorExact,retainedValue]
    exact retained
  · unfold quotient
    rw [denominatorExact,omittedValue]
    exact omitted
  · rw [fullValue,retainedValue,omittedValue]
    exact EnergyValues.selected_partition _ _ _

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.Returned
