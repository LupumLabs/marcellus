import Navier.FreeSurfaceResponseCurl.Continuation.SourceOperands
import Navier.FreeSurfaceResponseCurl.Continuation.Rows

/-! Receipt-anchored continuation through the following prescribed wind cell. -/

open Aeneas Aeneas.Std Result

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Reconstruction ResidualWords
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseSource Capture
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters capturedRows)
open Navier.FreeSurfaceResponseCurl.Transport.Source (Endpoint)
open Navier.Semantics FreeSurfaceModeStateSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Same operator, exact clock and bitwise coefficient and load comparisons. -/
theorem receiptContact_of_word_checks (first next : Receipt)
    (operator : first.operator = next.operator)
    (clock : (Commit.endpointTime first).bits = next.start.bits)
    (source : NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.same_values
      (Commit.endpoint first) next.source = ok true)
    (loads : NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.same_loads
      first.end_load next.start_load = ok true) : ReceiptContact first next :=
  ⟨congrArg (fun o => o.«parameters».bits) operator, congrArg (fun o => o.order) operator, clock,
    (HistoryMatch.same_values_true_iff _ _).1 source, (HistoryMatch.same_loads_true_iff _ _).1 loads⟩

theorem ReceiptContact.base_coefficients {first next : Receipt} (contact : ReceiptContact first next) :
    (sourceBase first).coefficients = Meaning.old next := by
  rw [contact.base_eq]
  funext m
  exact wordState_denotes _ _

def originalStageRow (receipt : Receipt) (domain : Meaning.Domain receipt)
    (old : Fin 3 → Coefficients) (stages : Fin 2 → Fin 3 → Coefficients)
    (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2) : ℝ :=
  let p := Meaning.parameters receipt domain
  let k := Meaning.frequency m
  let chart := value p k (Meaning.np receipt) (Meaning.nt receipt)
  let rate := Temporal.rate receipt.method (Meaning.duration receipt) (old m) (fun j => stages j m) stage
  fullResidual p.semanticPoint k (stateInclusion p.semanticPoint k (chart rate))
      (chart (stages stage m)) (Meaning.load receipt domain m stage) (basisForm p k row ph)

/-- The two exact stage parts use the original problem denoted by the source
receipt, with newly computed stage coefficients as the unknowns. -/
theorem sourceStageRow_denotes (receipt : Receipt) (domain : Meaning.Domain receipt)
    (old : Fin 3 → Coefficients) (stages : Fin 2 → Fin 3 → Coefficients)
    (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2) :
    (sourceWindCell receipt (Meaning.Domain.parameters (self := receipt) domain)).physicalStageRow old stages m stage row ph =
      originalStageRow receipt domain old stages m stage row ph := by
  unfold WindCell.physicalStageRow WindCell.physicalRow
  dsimp only
  rw [sourceWindCell_load, sourceWindCell_parameters]
  simp only [sourceWindCell, receiptOrder, rationalWord_cast, originalStageRow, Meaning.load]
  rfl

theorem originalStageRow_at_receipt (receipt : Receipt) (domain : Meaning.Domain receipt)
    (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2)
    (activeStage : stage.val < stageCount receipt.method) :
    originalStageRow receipt domain (Meaning.old receipt) (fun j mode => Meaning.stages receipt mode j)
      m stage row ph = rowScale (Meaning.parameters receipt domain) (Meaning.frequency m) row *
        Meaning.rowResidual receipt domain m stage ph row (capturedRows receipt m ph) :=
  (Meaning.captured_row_meaning receipt domain m stage ph row 0#usize .Kinematic activeStage).symm

/-- The first split seeds the successor with the stored graph and the exact
projected velocity increment. Its duration is the first receipt's word. -/
theorem source_initial_split {first : Receipt} (endpoint : Endpoint first)
    (admitted : AdmittedParameters first) (positive : PositiveWord first.duration.bits.val)
    (g : Projection.Rate) :
    let a := sourceBase first
    let b := sourceRadical endpoint g
    Projection.activeVelocity (originalParameters first admitted) (Projection.sourceOrder endpoint)
        (fun s m ph i => (a.velocity s m ph i : ℝ) + (Real.sqrt 2)⁻¹ * (b.velocity s m ph i : ℝ)) =
      Projection.sourceSplitVelocity endpoint admitted g ∧
    ∀ m ph, carryCoefficients a b m heightRow ph =
      wordValue (entry (entry (Commit.endpoint first) m).height ph).bits.val := by
  dsimp only
  constructor
  · rw [Projection.sourceSplitVelocity_eq_active endpoint admitted positive, sourceBase_velocity endpoint]
    congr 1
    funext s m ph i
    simp only [sourceRadical, Projection.durationRate, Rat.cast_mul, Projection.sourceDuration_cast]
    ring
  · intro m ph
    simp [carryCoefficients, StageState.coefficients, sourceBase, sourceRadical, wordState, rationalWord_cast]

/-- Exact row checks for both rational runs imply zero physical stage residuals
for the reset and the carried split. Only the rational part is forced. -/
theorem successful_source_stage_rows {first next : Receipt} (endpoint : Endpoint first)
    (domain : Meaning.Domain next) (contact : ReceiptContact first next) (g : Projection.Rate) (pair : StagePair)
    (resetFits : (sourceWindCell next (Meaning.Domain.parameters (self := next) domain)).Fits (sourceBase first) pair.reset)
    (radicalFits : (sourceWindCell next (Meaning.Domain.parameters (self := next) domain)).zeroLoad.Fits (sourceRadical endpoint g) pair.radical)
    (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2)
    (activeStage : stage.val < stageCount next.method)
    (activeRow : (sourceWindCell next (Meaning.Domain.parameters (self := next) domain)).ActiveRow row) :
    originalStageRow next domain (Meaning.old next) (fun j => (pair.reset j).coefficients) m stage row ph = 0 ∧
    originalStageRow next domain
      (fun mode => Meaning.old next mode + (Real.sqrt 2)⁻¹ • (sourceRadical endpoint g).coefficients mode)
      (fun j => carryCoefficients (pair.reset j) (pair.radical j)) m stage row ph = 0 := by
  rw [← contact.base_coefficients, ← sourceStageRow_denotes, ← sourceStageRow_denotes]
  exact ⟨(sourceWindCell next (Meaning.Domain.parameters (self := next) domain)).fitted_physical_rows _ _ resetFits m stage row ph activeStage activeRow,
    (sourceWindCell next (Meaning.Domain.parameters (self := next) domain)).fitted_carried_rows _ _ pair resetFits radicalFits m stage row ph
      activeStage activeRow⟩

end
end Navier.FreeSurfaceResponseCurl.Continuation
