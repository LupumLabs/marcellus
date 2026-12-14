import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Authority
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Evaluation
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Selection

/-! The successful preview computes target minus current vertical enstrophy
at the authenticated endpoint of the same original receipt. -/

open Aeneas Aeneas.Std Result NavierVerticalEnstrophyPredictionSource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response
open free_surface.response.vertical_enstrophy
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The three successful calls on the production preview path bind the exact
    original parameter words, last endpoint clock, cumulative source mask,
    and candidate projection to the sign and scale of the returned registers. -/
theorem successful_source_prediction (source : State) (target : Operator) (receipt : Receipt)
    (history : detail.CommitHistory) (words : transfer.VerticalEnstrophyTransferWords) (output : Components)
    (admitted : AdmittedParameters receipt)
    (accepted : detail.validate_detail_transfer source target receipt = ok (.Ok history))
    (captured : transfer.capture_words source target history.surviving = ok (some words))
    (actual : kernel.endpoint.evaluate words = ok (.Ok output)) :
    let parameters := originalParameters receipt admitted
    let before := currentEndpointSlope receipt history.surviving.transverse source.operator.order.transverse
    let after := mappedEndpointSlope receipt history.surviving.transverse source.operator.order.transverse
      target.order.transverse
    words.«parameters» = receipt.operator.«parameters».bits ∧
    words.endpoint_time = (Navier.FreeSurfaceResponseDetailSource.Commit.endpointTime receipt).bits ∧
    words.steps = history.steps ∧
    kernel.ODD_DENOMINATOR = ok 8442559125#u64 ∧
    (∀ mode : Fin 3, signedRatioValue (entry output.modes mode) output.binary_exponent =
      modeVerticalEnstrophy parameters mode (after mode) - modeVerticalEnstrophy parameters mode (before mode)) ∧
    (∀ beforePoloidal afterPoloidal : Profiles, signedRatioValue output.total output.binary_exponent =
      verticalEnstrophy parameters afterPoloidal after - verticalEnstrophy parameters beforePoloidal before) := by
  dsimp only
  have authority := validation_successful source target receipt history accepted
  have selection := capture_successful source target history.surviving words captured
  have evaluation := evaluation_successful words output actual
  have parameters := selection.parameters.trans authority.source_parameters
  have time := selection.endpoint_time.trans authority.endpoint_time
  have steps := selection.steps.trans authority.steps
  have sourceWords (mode : Fin 3) (phase : Fin 2) :=
    (selection.source_rows mode phase).trans (authority.transverse mode phase)
  have before := current_endpoint_slope receipt history.surviving.transverse source.operator.order.transverse
    words.source_transverse sourceWords
  have after := mapped_endpoint_slope receipt history.surviving.transverse source.operator.order.transverse
    target.order.transverse words.source_transverse words.target_transverse sourceWords selection.target_rows
  have modes (mode : Fin 3) := evaluation.modes mode
  simp only [sourceOrder, targetOrder, parameters, selection.source_order, selection.target_order] at modes
  have modal (mode : Fin 3) := (modes mode).trans
    (original_word_difference receipt admitted words.source_transverse words.target_transverse
      source.operator.order.transverse target.order.transverse mode)
  simp only [before, after] at modal
  refine ⟨parameters, time, steps, odd_denominator, modal, ?_⟩
  intro beforePoloidal afterPoloidal
  let current := currentEndpointSlope receipt history.surviving.transverse source.operator.order.transverse
  let mapped := mappedEndpointSlope receipt history.surviving.transverse source.operator.order.transverse
    target.order.transverse
  change _ = verticalEnstrophy _ afterPoloidal mapped - verticalEnstrophy _ beforePoloidal current
  rw [evaluation.total, verticalEnstrophy_sum _ afterPoloidal mapped (coefficientSlope_continuous _),
    verticalEnstrophy_sum _ beforePoloidal current (coefficientSlope_continuous _), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun mode _ => modal mode)

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
