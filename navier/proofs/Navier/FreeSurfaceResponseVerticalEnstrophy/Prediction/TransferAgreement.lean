import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Authority
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Selection

/-! Agreement between a preview and the retained words of a matching handoff. -/

open Aeneas Aeneas.Std Result
open NavierVerticalEnstrophyPredictionSource.free_surface.response
open NavierFreeSurfaceResponseDetailSource.free_surface.response.detail (DetailTransfer DetailTransferWords)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseSource.Capture (finiteWord)

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open Navier.FreeSurfaceResponseDetailSource

set_option autoImplicit false
set_option warningAsError true

/-- The preview's target phase agrees word for word with the retained phase
captured by the detail transfer for the same receipt, orders and survivor prefix. -/
theorem retained_transverse_agrees (source : State) (target : Operator) (previous : Receipt)
    (history : detail.CommitHistory) (words : vertical_enstrophy.transfer.VerticalEnstrophyTransferWords)
    (accepted : detail.validate_detail_transfer source target previous = ok (.Ok history))
    (selected : vertical_enstrophy.transfer.capture_words source target history.surviving = ok (some words))
    (handoff : DetailTransfer) (counts : Capture.admitted handoff)
    (same_previous : handoff.previous = previous)
    (same_source : handoff.source_operator.order = source.operator.order)
    (same_target : handoff.target.order = target.order)
    (same_survivors : handoff.source_surviving = history.surviving)
    (mode : Fin 3) (phase : Fin 2) (captured : DetailTransferWords)
    (actual : NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.DetailTransfer.capture
      handoff (finiteWord mode (by decide)) (finiteWord phase (by decide)) = ok (some captured)) :
    entry (entry words.target_transverse mode) phase = captured.retained_transverse := by
  have authority := validation_successful source target previous history accepted
  have selection := capture_successful source target history.surviving words selected
  rw [Capture.capture_call handoff mode phase counts] at actual
  cases actual
  rw [selection.target_rows mode phase, selection.source_rows mode phase,
    authority.transverse mode phase]
  simp only [Capture.packet, Capture.sourceTransverse, Capture.endpointMode, originalPhaseWords,
    same_previous, same_source, same_target, same_survivors]

end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.retained_transverse_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.retained_transverse_agrees
