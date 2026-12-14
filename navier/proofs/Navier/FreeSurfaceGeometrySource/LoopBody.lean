import Navier.FreeSurfaceGeometrySource.Advance

/-! Result soundness of the actual driver body. Each actual observation is
unconstrained and passed to the already proved transition. Native atomic-read
totality/memory behavior and finite-loop totality are separate outer seams. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.LoopBody

open free_surface.geometry Arithmetic SearchMeaning State Flow

def Running (query : Query) (state : search.Search) (outcome : Option Outcome) : Prop :=
  match outcome with
  | none => Invariant query state
  | some outcome => Outcomes.Sound query outcome

def BodyResult (query : Query)
    (returned : ControlFlow ((core.ops.range.RangeInclusive U16) × Meter × search.Search × Option Outcome)
      (Meter × search.Search × Option Outcome)) : Prop :=
  match returned with
  | .done (_, state, outcome) => Running query state outcome
  | .cont (_, _, state, outcome) => Running query state outcome

theorem body_sound {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {iterator : core.ops.range.RangeInclusive U16} {work : Meter} {prior : search.Search}
    {cancellation : Option free_surface.response.Cancellation} {outcome : Option Outcome}
    {returned : ControlFlow ((core.ops.range.RangeInclusive U16) × Meter × search.Search × Option Outcome)
      (Meter × search.Search × Option Outcome)}
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (before : Running query prior outcome)
    (called : search.run_loop.body query.graph query.words query.ray query.requirements limits cancellation rates
      iterator work prior outcome = ok returned) : BodyResult query returned := by
  simp only [search.run_loop.body] at called
  obtain ⟨pair, nextCall, tail⟩ := bind_success called
  rcases pair with ⟨item, nextIterator⟩
  cases item with
  | none =>
    change (ok (.done (work, prior, outcome)) : Result _) = ok returned at tail
    have same := Result.ok.inj tail
    cases same
    exact before
  | some item =>
    cases outcome with
    | some published =>
      change (ok (.cont (nextIterator, work, prior, some published)) : Result _) = ok returned at tail
      have same := Result.ok.inj tail
      cases same
      exact before
    | none =>
      change (do
        let observed ← Work.observe { meter := work, cancellation }
        let (result, next, meter) ← search.advance query limits rates prior work observed
        match result with
        | core.result.Result.Ok outcome => ok (.cont (nextIterator, meter, next, outcome))
        | core.result.Result.Err reason => do
          let refused ← search.unresolved (.Refused reason) next.«prefix» next.existence
          ok (.cont (nextIterator, meter, next, some refused))) = (ok returned : Result _) at tail
      obtain ⟨observed, observationCall, tail⟩ := bind_success tail
      obtain ⟨triple, advanceCall, tail⟩ := bind_success tail
      rcases triple with ⟨result, next, meter⟩
      have step := Advance.advance_sound facts before limitsSound ratesSound advanceCall
      cases result with
      | Err reason =>
        change (do
          let refused ← search.unresolved (.Refused reason) next.«prefix» next.existence
          ok (.cont (nextIterator, meter, next, some refused))) = (ok returned : Result _) at tail
        simp only [search.unresolved, bind_tc_ok, Result.ok.injEq] at tail
        cases tail
        exact Outcomes.unresolved_sound step (.Refused reason)
      | Ok published =>
        change (ok (.cont (nextIterator, meter, next, published)) : Result _) = ok returned at tail
        have same := Result.ok.inj tail
        cases same
        cases published <;> exact step

#print axioms body_sound

end Navier.FreeSurfaceGeometrySource.LoopBody
