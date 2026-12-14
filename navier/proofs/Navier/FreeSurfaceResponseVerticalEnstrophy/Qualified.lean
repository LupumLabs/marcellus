import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.Ratio
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.PhaseArithmetic

/-! The successful native capture and evaluator agree with the exact modal and
whole-band vertical enstrophy of the original receipt polynomial. -/

open Aeneas Aeneas.Std Result NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.catalogue_observation free_surface.response.vertical_enstrophy
open Source.SharedArithmetic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The actual returned modal registers and total represent the exact
    original-word values, at the precise supplied normalized time. -/
theorem successful_source_original_words (receipt : Receipt) (time : CellLocalTime)
    (input : VerticalEnstrophyWords) (output : kernel.Components)
    (timeAdmitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (captured : capture_words receipt time = ok (.Ok input))
    (actual : kernel.evaluate input = ok (.Ok output)) :
    (∀ mode : Fin 3, Source.ratioValue (entry output.modes mode) output.binary_exponent =
      modeFormula (capturedRows receipt) mode (wordValue time.bits.val)) ∧
    Source.ratioValue output.total output.binary_exponent =
      ∑ mode : Fin 3, modeFormula (capturedRows receipt) mode (wordValue time.bits.val) := by
  rw [Source.capture_words_eq] at captured
  have same : input = Source.packet receipt time := core.result.Result.Ok.inj (Result.ok.inj captured.symm)
  subst input
  let input := Source.packet receipt time
  let order := Source.transverseOrder input
  obtain ⟨weights, exponent, gram, physical, calls⟩ := Source.evaluation_successful input output actual
  have timed := Source.time_weights_successful time (Source.rows input 0 0).temporal.stages
    weights timeAdmitted calls.time_call
  have gramValue := Source.gram_matrix_successful order calls.order_bound gram calls.gram_call
  have physicalValue := Source.physical_scale_successful _ physical calls.physical_call
  change (natDenote physical.mantissa : ℝ) * (2 : ℝ)^physical.exponent.val =
    wordValue (entry (Source.rows (Source.packet receipt time) 0 0).«parameters» (0 : Fin 6)).val *
      wordValue (entry (Source.rows (Source.packet receipt time) 0 0).«parameters» (5 : Fin 6)).val^4 at physicalValue
  rw [Source.packet_rows] at physicalValue
  have modes (mode : Fin 3) : Source.ratioValue (entry output.modes mode) output.binary_exponent =
      modeFormula (capturedRows receipt) mode (wordValue time.bits.val) := by
    obtain ⟨cosine, sine, cosineCall, sineCall, packed⟩ := Source.modal_successful
      (entry input.rows mode) order exponent weights gram physical (entry output.modes mode) (calls.modal_calls mode)
    have refinePhase (phase : Fin 2) (form : Source.PhaseForm)
        (called : kernel.phase_form (Source.rows (Source.packet receipt time) mode phase)
          order exponent weights gram = ok (.Ok form)) :
        (intDenote form : ℝ) * (2 : ℝ)^(2 * (exponent.val - weights.fractional_bits.val)) =
          phaseGramSum (capturedRows receipt mode phase) (wordValue time.bits.val) := by
      rw [Source.packet_rows] at called
      have aligned := same_base_fields receipt mode phase
      have sameOrder : order = entry (capturedRows receipt mode phase).order (1 : Fin 2) := by
        rw [aligned.2.1]
        rfl
      have sameTime : Source.TimeMeaning time (capturedRows receipt mode phase).temporal.stages weights := by
        rw [aligned.2.2]
        change Source.TimeMeaning time (Source.rows (Source.packet receipt time) 0 0).temporal.stages weights at timed
        simpa only [Source.packet_rows] using timed
      exact Source.phase_form_successful _ order exponent weights gram time sameTime gramValue
        sameOrder calls.order_bound form called
    have packedValue : (natDenote (entry output.modes mode) : ℤ) = (intDenote cosine + intDenote sine) *
        integerWaveSquare (capturedRows receipt mode 0)^2 * (natDenote physical.mantissa : ℤ) := by
      change (natDenote (entry output.modes mode) : ℤ) = (intDenote cosine + intDenote sine) *
        integerWaveSquare (Source.rows (Source.packet receipt time) mode 0)^2 *
          (natDenote physical.mantissa : ℤ) at packed
      simpa only [Source.packet_rows] using packed
    exact Source.modal_ratio_eq (capturedRows receipt) mode (wordValue time.bits.val)
      (entry output.modes mode) output.binary_exponent _ physical cosine sine calls.exponent_value packedValue physicalValue
      (refinePhase 0 cosine cosineCall) (refinePhase 1 sine sineCall)
  refine ⟨modes, ?_⟩
  rw [Source.total_ratio_eq output calls.total]
  exact Finset.sum_congr rfl (fun mode _ => modes mode)

/-- Successful source evaluation gives the physical modal and whole-band
    depth integral in the original reference slab. `CellLocalTime` and the
    original parameter words carry their native admission conditions. -/
theorem successful_source_verticalEnstrophy (receipt : Receipt) (time : CellLocalTime)
    (input : VerticalEnstrophyWords) (output : kernel.Components)
    (timeAdmitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (parametersAdmitted : AdmittedParameters receipt)
    (captured : capture_words receipt time = ok (.Ok input))
    (actual : kernel.evaluate input = ok (.Ok output)) :
    let parameters := originalParameters receipt parametersAdmitted
    let poloidal := slopeProfile .poloidal (capturedRows receipt) (wordValue time.bits.val)
    let transverse := slopeProfile .transverse (capturedRows receipt) (wordValue time.bits.val)
    kernel.ODD_DENOMINATOR = ok 8442559125#u64 ∧
      (∀ mode : Fin 3, Source.ratioValue (entry output.modes mode) output.binary_exponent =
        modeVerticalEnstrophy parameters mode (transverse mode)) ∧
      Source.ratioValue output.total output.binary_exponent = verticalEnstrophy parameters poloidal transverse := by
  obtain ⟨modes, total⟩ := successful_source_original_words receipt time input output timeAdmitted captured actual
  exact ⟨Source.odd_denominator,
    fun mode => (modes mode).trans (modeFormula_eq receipt parametersAdmitted mode time.bits),
    total.trans (totalFormula_eq receipt parametersAdmitted time.bits)⟩

end

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.Source.capture_words_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.capture_words_original

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.successful_source_original_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_source_original_words

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.successful_source_verticalEnstrophy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms successful_source_verticalEnstrophy

end Navier.FreeSurfaceResponseVerticalEnstrophy
