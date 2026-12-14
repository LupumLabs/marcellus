import Navier.FreeSurfaceResponseCurl.Source.ModalQualification
import Navier.FreeSurfaceResponseCurl.Source.PhaseJets
import Navier.FreeSurfaceResponseCurl.Source.Point

/-! The actual successful modal evaluator returns the metre-coordinate curl
of the velocity polynomial of the original six captured receipt rows. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy
  (AdmittedParameters capturedRows same_base_fields originalParameters)
open Navier.FreeSurfaceResponseVerticalEnstrophy.Source (TimeMeaning)
open Navier.Semantics FreeSurfaceHorizontalRealization
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open Source

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure ReceiptCurlMeaning (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (output : Array VorticityMode 3#usize) : Prop where
  depth_range : wordValue depth.bits.val ∈ Set.Icc (0 : ℝ) 1
  time_range : wordValue time.bits.val ∈ Set.Icc (0 : ℝ) 1
  chart : ModalChart output
  modes : ∀ mode : Fin 3, ModeMeaning (entry output mode) (responseBand.frequency mode).wavevector
    (receiptCoefficient receipt admitted time.bits depth.bits mode)

theorem successful_source_vorticity (receipt : Receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (output : Array VorticityMode 3#usize) (admitted : AdmittedParameters receipt)
    (depthAdmitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (timeAdmitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (captured : capture_words receipt depth time = ok (.Ok input))
    (actual : kernel.evaluate input = ok (.Ok output)) :
    ReceiptCurlMeaning receipt admitted depth time output := by
  rw [capture_words_eq] at captured
  cases captured
  have evaluated : ModalChart output ∧ ∀ mode : Fin 3, ModeMeaning (entry output mode)
      (responseBand.frequency mode).wavevector (receiptCoefficient receipt admitted time.bits depth.bits mode) := by
    refine qualify_evaluation receipt depth time admitted output actual
      (fun chart call => (JetArithmetic.depth_parts_successful depth chart depthAdmitted call).2) ?_
    intro mode phase weights chart returned timeCall depthCall jetCall
    have timed := TimeInterpolation.interpolation_successful time
      (capturedRows receipt 0 0).temporal.stages weights timeAdmitted timeCall
    have aligned := (same_base_fields receipt mode phase).2.2
    have rowTime : TimeMeaning time (capturedRows receipt mode phase).temporal.stages weights := by
      rw [aligned]
      exact timed
    have depthValue := (JetArithmetic.depth_parts_successful depth chart depthAdmitted depthCall).1
    exact phase_jets_successful (capturedRows receipt mode phase) time weights depth chart
      rowTime depthValue returned jetCall
  exact ⟨CatalogueObservation.TimeWord.range _ depthAdmitted,
    CatalogueObservation.TimeWord.range _ timeAdmitted, evaluated.1, evaluated.2⟩

theorem ReceiptCurlMeaning.turn_curl_eq {receipt : Receipt} {admitted : AdmittedParameters receipt}
    {depth : VorticityDepth} {time : CellLocalTime} {output : Array VorticityMode 3#usize}
    (meaning : ReceiptCurlMeaning receipt admitted depth time output) (turns : Horizontal) (axis : Fin 3) :
    let p := originalParameters receipt admitted
    cartesianCurl (receiptVelocity receipt admitted time.bits)
      (p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth)
      (p.period • turns) axis = turnHeight (fun mode => modeCoefficient (entry output mode) axis) turns := by
  intro p
  rw [receipt_curl_eq]
  apply congrArg (fun coefficients => turnHeight coefficients turns)
  funext mode
  exact ((meaning.modes mode).coefficient_eq axis).symm

/-- Point synthesis acts on the actual modal result and bounds the same three
Cartesian derivatives at the original turn coordinates. -/
theorem ReceiptCurlMeaning.point_enclosure {receipt : Receipt} {admitted : AdmittedParameters receipt}
    {depth : VorticityDepth} {time : CellLocalTime} {modes : Array VorticityMode 3#usize}
    (meaning : ReceiptCurlMeaning receipt admitted depth time modes)
    (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (output : Array VorticityInterval 3#usize)
    (actual : kernel.evaluate_point modes point = ok (.Ok output)) (axis : Fin 3) :
    let p := originalParameters receipt admitted
    pointContains (entry output axis)
      (cartesianCurl (receiptVelocity receipt admitted time.bits)
        (p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth)
        (p.period • turnCoordinates point) axis) := by
  have enclosure := successful_point_encloses modes point output actual meaning.chart axis
  rw [modalPoint_eq_turnHeight modes point _ meaning.modes] at enclosure
  intro p
  rwa [receipt_curl_eq]

theorem successful_source_point_vorticity (receipt : Receipt)
    (depth : VorticityDepth) (time : CellLocalTime) (input : VorticityWords)
    (modes : Array VorticityMode 3#usize) (admitted : AdmittedParameters receipt)
    (depthAdmitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (timeAdmitted : CatalogueObservation.TimeWord.Admitted time.bits.val)
    (captured : capture_words receipt depth time = ok (.Ok input))
    (modal : kernel.evaluate input = ok (.Ok modes))
    (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (output : Array VorticityInterval 3#usize)
    (actual : kernel.evaluate_point modes point = ok (.Ok output)) (axis : Fin 3) :
    let p := originalParameters receipt admitted
    pointContains (entry output axis)
      (cartesianCurl (receiptVelocity receipt admitted time.bits)
        (p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth)
        (p.period • turnCoordinates point) axis) :=
  (successful_source_vorticity receipt depth time input modes admitted depthAdmitted timeAdmitted
    captured modal).point_enclosure point output actual axis

end
end Navier.FreeSurfaceResponseCurl
