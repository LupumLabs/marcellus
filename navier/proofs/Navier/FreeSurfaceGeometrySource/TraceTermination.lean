import Navier.FreeSurfaceGeometrySource.TraceResources

/-! Every infinite schedule of independent Bool observations has a finite
terminating trace of actual pure transition equations. This does not synthesize
observations from the extracted opaque atomic-read symbol. Native realization
is an explicit outer seam. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.TraceTermination

open free_surface.geometry Arithmetic SearchMeaning State

inductive From : (Nat → Bool) → List Bool → Prop where
  | nil (source : Nat → Bool) : From source []
  | cons {source : Nat → Bool} {head : Bool} {tail : List Bool}
      (observed : head = source 0) (rest : From (fun position => source (position+1)) tail) :
      From source (head :: tail)

theorem exists_trace {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (state : search.Search) (meter : Meter) (source : Nat → Bool) (invariant : Invariant query state) :
    ∃ observations outcome finalState finalMeter,
      Trace.Calls query limits rates state meter observations outcome finalState finalMeter ∧ From source observations := by
  have every : ∀ remaining : Nat, ∀ (state : search.Search) (meter : Meter) (source : Nat → Bool),
      remaining = limits.nodes.val-state.inspected.val → Invariant query state →
      ∃ observations outcome finalState finalMeter,
        Trace.Calls query limits rates state meter observations outcome finalState finalMeter ∧ From source observations := by
    intro remaining
    induction remaining using Nat.strong_induction_on with
    | h remaining induction =>
      intro state meter source measured invariant
      obtain ⟨triple, called⟩ := AdvanceTotal.advance_total query limits rates state meter (source 0) invariant limitsSound
      rcases triple with ⟨result, next, after⟩
      cases result with
      | Err reason =>
        exact ⟨[source 0], .Unresolved (.Refused reason) next.«prefix» next.existence, next, after,
          .refused called, .cons rfl (.nil _)⟩
      | Ok published =>
        cases published with
        | some outcome =>
          exact ⟨[source 0], outcome, next, after, .published called, .cons rfl (.nil _)⟩
        | none =>
          have before := TraceResources.continued_before called
          have progress := (AdvanceAccounting.bound_and_progress invariant limitsSound called).2 rfl
          have nextInvariant := Advance.advance_sound facts invariant limitsSound ratesSound called
          have smaller : limits.nodes.val-next.inspected.val < remaining := by scalar_tac
          obtain ⟨observations, outcome, finalState, finalMeter, tail, matched⟩ := induction
            (limits.nodes.val-next.inspected.val) smaller next after (fun position => source (position+1)) rfl nextInvariant
          exact ⟨source 0 :: observations, outcome, finalState, finalMeter,
            .continued called tail, .cons rfl matched⟩
  exact every (limits.nodes.val-state.inspected.val) state meter source rfl invariant

theorem bounded_sound_trace {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (state : search.Search) (meter : Meter) (source : Nat → Bool) (invariant : Invariant query state) :
    ∃ observations outcome finalState finalMeter,
      Trace.Calls query limits rates state meter observations outcome finalState finalMeter ∧
      From source observations ∧ observations.length ≤ 129 ∧
      Accounting.Bound meter finalMeter 512 128 384 1152 ∧ Outcomes.Sound query outcome := by
  obtain ⟨observations, outcome, finalState, finalMeter, called, matched⟩ :=
    exists_trace facts limitsSound ratesSound state meter source invariant
  have resource := TraceResources.ceilings facts limitsSound ratesSound called invariant
  exact ⟨observations, outcome, finalState, finalMeter, called, matched, resource.2, resource.1,
    Trace.sound facts limitsSound ratesSound called invariant⟩

#print axioms exists_trace
#print axioms bounded_sound_trace

end Navier.FreeSurfaceGeometrySource.TraceTermination
