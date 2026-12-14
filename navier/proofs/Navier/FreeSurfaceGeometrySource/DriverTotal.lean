import Navier.FreeSurfaceGeometrySource.AdvanceTotal
import Navier.FreeSurfaceGeometrySource.LoopBody
import Navier.FreeSurfaceGeometrySource.DriverRange

/-! Actual driver termination under an explicit outer observation-totality
premise. The pure transition already accepts every independent Bool. This
theorem does not identify an opaque extracted read with native atomic behavior
or assert that a real cancellation token has one immutable observation. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.DriverTotal

open free_surface.geometry Arithmetic SearchMeaning State

def ObservationTotal (cancellation : Option free_surface.response.Cancellation) : Prop :=
  ∀ meter : Meter, ∃ observed, Work.observe { meter, cancellation } = ok observed

abbrev Frame := DriverRange.Iterator × Meter × search.Search × Option Outcome

def Ready (query : Query) (frame : Frame) : Prop :=
  DriverRange.Bounded frame.1 ∧ LoopBody.Running query frame.2.2.1 frame.2.2.2

def measure (frame : Frame) : Nat := DriverRange.remaining frame.1

def BodyPost (query : Query) (before : Frame)
    (returned : ControlFlow Frame (Meter × search.Search × Option Outcome)) : Prop :=
  match returned with
  | .done (_, state, outcome) => LoopBody.Running query state outcome
  | .cont next => Ready query next ∧ measure next < measure before

theorem body_spec (query : Query) (limits : free_surface.geometry.Limits) (rates : kernel.Rates)
    (cancellation : Option free_surface.response.Cancellation) (frame : Frame)
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (observationTotal : ObservationTotal cancellation) (ready : Ready query frame) :
    search.run_loop.body query.graph query.words query.ray query.requirements limits cancellation rates
      frame.1 frame.2.1 frame.2.2.1 frame.2.2.2 ⦃ BodyPost query frame ⦄ := by
  rcases frame with ⟨iterator, meter, state, outcome⟩
  obtain ⟨item, nextIterator, nextCall, iteratorFacts⟩ := DriverRange.next_total iterator ready.1
  cases item with
  | none =>
    simp only [search.run_loop.body, nextCall, bind_tc_ok]
    exact ready.2
  | some item =>
    have nextBound := iteratorFacts.1
    have smaller : DriverRange.remaining nextIterator < DriverRange.remaining iterator := by
      have decreasing := iteratorFacts.2
      omega
    cases outcome with
    | some published =>
      simp only [search.run_loop.body, nextCall, bind_tc_ok, core.option.Option.is_none]
      exact ⟨⟨nextBound, ready.2⟩, smaller⟩
    | none =>
      obtain ⟨observed, observationCall⟩ := observationTotal meter
      obtain ⟨triple, advanceCall⟩ := AdvanceTotal.advance_total query limits rates state meter observed ready.2 limitsSound
      rcases triple with ⟨result, nextState, nextMeter⟩
      have preserved := Advance.advance_sound facts ready.2 limitsSound ratesSound advanceCall
      simp only [search.run_loop.body, nextCall, bind_tc_ok, core.option.Option.is_none,
        observationCall, advanceCall]
      cases result with
      | Err reason =>
        change (do let result ← search.unresolved (.Refused reason) nextState.«prefix» nextState.existence; _) ⦃ _ ⦄
        simp only [search.unresolved, bind_tc_ok, spec_ok, BodyPost, Ready, measure]
        exact ⟨⟨nextBound, Outcomes.unresolved_sound preserved (.Refused reason)⟩, smaller⟩
      | Ok nextOutcome =>
        change (ok (ControlFlow.cont (nextIterator, nextMeter, nextState, nextOutcome)) :
          Result (ControlFlow Frame (Meter × search.Search × Option Outcome))) ⦃ _ ⦄
        simp only [spec_ok, BodyPost, Ready, measure]
        constructor
        · constructor
          · exact nextBound
          · cases nextOutcome <;> exact preserved
        · exact smaller

theorem loop_total (query : Query) (limits : free_surface.geometry.Limits) (rates : kernel.Rates)
    (cancellation : Option free_surface.response.Cancellation) (frame : Frame)
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (observationTotal : ObservationTotal cancellation) (ready : Ready query frame) :
    ∃ returned, search.run_loop frame.1 query.graph query.words query.ray query.requirements limits frame.2.1
      cancellation rates frame.2.2.1 frame.2.2.2 = ok returned ∧
      LoopBody.Running query returned.2.1 returned.2.2 := by
  have termination : search.run_loop frame.1 query.graph query.words query.ray query.requirements limits frame.2.1
      cancellation rates frame.2.2.1 frame.2.2.2 ⦃ returned => LoopBody.Running query returned.2.1 returned.2.2 ⦄ := by
    unfold search.run_loop
    apply loop.spec_decr_nat measure (Ready query)
      (fun (returned : Meter × search.Search × Option Outcome) => LoopBody.Running query returned.2.1 returned.2.2)
    · intro current admitted
      rcases current with ⟨iterator, meter, state, outcome⟩
      dsimp only [Frame]
      have exactBody := body_spec query limits rates cancellation (iterator, meter, state, outcome)
        facts limitsSound ratesSound observationTotal admitted
      dsimp only [Frame, BodyPost] at exactBody
      apply spec_mono exactBody
      intro returned accepted
      cases returned <;> exact accepted
    · exact ready
  exact spec_imp_exists termination

#print axioms body_spec
#print axioms loop_total

end Navier.FreeSurfaceGeometrySource.DriverTotal
