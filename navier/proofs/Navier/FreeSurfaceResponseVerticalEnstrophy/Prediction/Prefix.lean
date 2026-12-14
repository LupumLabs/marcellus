import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Semantics

/-! The current and mapped polynomials at the same original receipt endpoint. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open Navier.FreeSurfaceResponseDetail (Receipt cellValue cell_endpoint decoded decoded_retained endpointWords)
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def originalPhaseWords (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) : PhaseWords :=
  Navier.FreeSurfaceResponseSource.Capture.phaseBits
    (entry (Commit.endpoint receipt) mode).transverse phase

theorem original_phase_words (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    originalPhaseWords receipt mode phase = endpointWords (capturedRows receipt mode phase) .transverse := by
  cases method : receipt.method
  all_goals simp only [originalPhaseWords, endpointWords,
    Navier.FreeSurfaceResponseDetail.sectorStage, capturedRows,
    Navier.FreeSurfaceResponseSource.Capture.captured, Navier.FreeSurfaceResponseSource.Capture.descriptor,
    method, Commit.endpoint, Commit.endpointIndex]
  all_goals rfl

def CurrentCoordinate (receipt : Receipt) (surviving order : Usize) (i : Fin 8) : Prop :=
  i.val < receipt.operator.order.transverse.val ∧ i.val < surviving.val ∧ i.val < order.val

instance (receipt : Receipt) (surviving order : Usize) (i : Fin 8) :
    Decidable (CurrentCoordinate receipt surviving order i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def currentEndpointSlope (receipt : Receipt) (surviving order : Usize) : Profiles :=
  coefficientSlope (fun mode phase i =>
    if CurrentCoordinate receipt surviving order i
    then cellValue (capturedRows receipt mode phase) .transverse i 1 else 0)

def mappedEndpointSlope (receipt : Receipt) (surviving order target : Usize) : Profiles :=
  coefficientSlope (fun mode phase i =>
    if CurrentCoordinate receipt surviving order i ∧ i.val < target.val
    then cellValue (capturedRows receipt mode phase) .transverse i 1 else 0)

theorem current_endpoint_slope (receipt : Receipt) (surviving order : Usize) (words : EndpointWords)
    (verified : ∀ mode phase, entry (entry words mode) phase =
      WordPartition.retained (originalPhaseWords receipt mode phase) receipt.operator.order.transverse surviving) :
    endpointSlope words order = currentEndpointSlope receipt surviving order := by
  unfold endpointSlope currentEndpointSlope
  congr 1
  funext mode phase i
  rw [endpointCoefficient, verified, cell_endpoint, ← original_phase_words]
  simp only [decoded_retained, CurrentCoordinate]
  by_cases original : i.val < receipt.operator.order.transverse.val <;>
    by_cases parent : i.val < surviving.val <;> by_cases active : i.val < order.val <;>
    simp [original, parent, active]

theorem mapped_endpoint_slope (receipt : Receipt) (surviving order target : Usize)
    (words mapped : EndpointWords)
    (verified : ∀ mode phase, entry (entry words mode) phase =
      WordPartition.retained (originalPhaseWords receipt mode phase) receipt.operator.order.transverse surviving)
    (selected : ∀ mode phase, entry (entry mapped mode) phase =
      WordPartition.retained (entry (entry words mode) phase) order target) :
    endpointSlope mapped target = mappedEndpointSlope receipt surviving order target := by
  unfold endpointSlope mappedEndpointSlope
  congr 1
  funext mode phase i
  rw [endpointCoefficient, selected, verified, cell_endpoint, ← original_phase_words]
  simp only [decoded_retained, CurrentCoordinate]
  by_cases original : i.val < receipt.operator.order.transverse.val <;>
    by_cases parent : i.val < surviving.val <;> by_cases active : i.val < order.val <;>
    by_cases keep : i.val < target.val <;>
    simp [original, parent, active, keep]

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
