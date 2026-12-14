import Navier.FreeSurfaceGeometrySource.Advance

/-! Traces record equations of the actual pure transition, with an independent
Bool observation per call. This is not a model of atomic reads. A native caller
must realize these observed calls; total read/termination premises are separate.
The relation below grants no result without actual transition-call equations. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Trace

open free_surface.geometry Arithmetic SearchMeaning State

inductive Calls (query : Query) (limits : free_surface.geometry.Limits) (rates : kernel.Rates) :
    search.Search → Meter → List Bool → Outcome → search.Search → Meter → Prop where
  | published {state next : search.Search} {meter after : Meter} {observed : Bool} {outcome : Outcome}
      (called : search.advance query limits rates state meter observed = ok (.Ok (some outcome), next, after)) :
      Calls query limits rates state meter [observed] outcome next after
  | refused {state next : search.Search} {meter after : Meter} {observed : Bool} {reason : GeometryRefusal}
      (called : search.advance query limits rates state meter observed = ok (.Err reason, next, after)) :
      Calls query limits rates state meter [observed]
        (.Unresolved (.Refused reason) next.«prefix» next.existence) next after
  | continued {state next finalState : search.Search} {meter after finalMeter : Meter}
      {observed : Bool} {observations : List Bool} {outcome : Outcome}
      (called : search.advance query limits rates state meter observed = ok (.Ok none, next, after))
      (tail : Calls query limits rates next after observations outcome finalState finalMeter) :
      Calls query limits rates state meter (observed :: observations) outcome finalState finalMeter

theorem sound {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {state finalState : search.Search} {meter finalMeter : Meter} {observations : List Bool} {outcome : Outcome}
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (calls : Calls query limits rates state meter observations outcome finalState finalMeter)
    (invariant : Invariant query state) : Outcomes.Sound query outcome := by
  induction calls with
  | published called =>
    exact Advance.advance_sound facts invariant limitsSound ratesSound called
  | refused called =>
    have certificate := Advance.advance_sound facts invariant limitsSound ratesSound called
    exact Outcomes.unresolved_sound certificate _
  | continued called tail induction =>
    have preserved := Advance.advance_sound facts invariant limitsSound ratesSound called
    exact induction preserved

#print axioms sound

end Navier.FreeSurfaceGeometrySource.Trace
