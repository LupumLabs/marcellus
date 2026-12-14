import Navier.FreeSurface.Success
import Navier.FreeSurface.AdmissionRegressions

/-! End-to-end constructor/advance progress and finite FIFO edge cases. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.FreeSurface.SuccessRegressions

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private theorem unit_ratios : Admission.RatiosAdmitted (AdmissionRegressions.uniformRatios 1#u32 1#u32) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

theorem zero_cell_actual (chart : free_surface.Chart) :
    ∃ parameters owner receipt after remaining,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩ = ok (.Ok owner) ∧
      free_surface.commit.Producer.advance owner (AdmissionRegressions.packet AdmissionRegressions.zeroPayload)
        ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      Success.ReceiptMeaning owner (AdmissionRegressions.packet AdmissionRegressions.zeroPayload) receipt ∧
      Success.OwnerInvariant after ∧ remaining.remaining = 0#u32 := by
  obtain ⟨piece, parsed, pieceMeaning, noSwap⟩ := AdmissionRegressions.zero_packet
  have admitted := (Admission.admit_of_success _ _ _ piece parsed).1
  have noEvent : Success.swap (AdmissionRegressions.packet AdmissionRegressions.zeroPayload) = false :=
    pieceMeaning.2.2.symm.trans noSwap
  have legal : Success.LegalPrefix 0#u16 AdmissionRegressions.zeroPhase (List.replicate 513 0)
      [AdmissionRegressions.packet AdmissionRegressions.zeroPayload] := by
    refine ⟨admitted, ?_, True.intro⟩
    simp [Success.nextEvents, noEvent]
  have amplitude : Admission.AmplitudeAdmitted AdmissionRegressions.zeroPhase := by
    norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  have ball (parameters : free_surface.Parameters24)
      (_ : Admission.ParametersMeaning (AdmissionRegressions.uniformRatios 1#u32 1#u32) parameters) :
      Evolution.QBall parameters AdmissionRegressions.zeroPhase AdmissionRegressions.zeroPhase := by
    simp [Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  obtain ⟨parameters, owner, receipts, after, remaining, parametersCall, constructor, executed,
    invariant, _, debit, _, _⟩ := Success.constructor_prefix_total
      (AdmissionRegressions.uniformRatios 1#u32 1#u32)
      ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩
      [AdmissionRegressions.packet AdmissionRegressions.zeroPayload] ⟨1#u32⟩ unit_ratios
      amplitude ball legal (by decide)
  cases executed with
  | cons actual meaning tail =>
    cases tail
    refine ⟨parameters, owner, _, after, remaining, parametersCall, constructor, actual, meaning, invariant, ?_⟩
    simp only [List.length_cons, List.length_nil] at debit
    scalar_tac

theorem sequence_wrap : Success.nextSequence 65535#u16 = 0#u16 := rfl

theorem four_events_admitted :
    (Success.nextEvents ([0, 1, 1, 1] ++ List.replicate 509 0) true).sum = 4 := by
  simp [Success.nextEvents]

theorem fifth_event_refused :
    ¬(Success.nextEvents ([0, 1, 1, 1, 1] ++ List.replicate 508 0) true).sum ≤ 4 := by
  simp [Success.nextEvents]

theorem oldest_event_evicted :
    (Success.nextEvents ([1, 1, 1, 1] ++ List.replicate 509 0) true).sum = 4 := by
  simp [Success.nextEvents]

end Navier.FreeSurface.SuccessRegressions
