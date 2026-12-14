import Navier.FreeSurfaceGeometrySource.NonExclusion
import Navier.FreeSurfaceGeometrySource.EstablishSource
import Navier.FreeSurfaceGeometrySource.Exclusion

/-! Result soundness of the actual arbitrary-observation transition. This
conditional theorem is separate from totality, arithmetic failure exclusion,
and the finite driver/resource proof. Checked refusals retain certificates. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Advance

open free_surface.geometry Arithmetic SearchMeaning State Flow

theorem advance_sound {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {prior afterSearch : search.Search} {work after : Meter} {cancelled : Bool}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (facts : Facts query) (invariant : Invariant query prior) (limitsSound : Limits.Sound limits)
    (ratesSound : Rates.Sound query.graph query.words rates)
    (called : search.advance query limits rates prior work cancelled = ok (returned, afterSearch, after)) :
    Outcomes.StepSound query returned afterSearch := by
  have actualCall := called
  let completion : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter) := ok (returned, afterSearch, after)
  by_cases exhausted : prior.inspected >= limits.nodes
  · simp only [search.advance, if_pos exhausted, search.unresolved, bind_tc_ok,
      Result.ok.injEq, Prod.mk.injEq] at called
    obtain ⟨sameResult, sameState, sameMeter⟩ := called
    cases sameResult
    exact Outcomes.unresolved_sound invariant.certificate .Nodes
  · simp only [search.advance, if_neg exhausted] at called
    obtain ⟨pair, nodeCall, tail⟩ := bind_success called
    rcases pair with ⟨nodeResult, nodeWork⟩
    cases nodeResult with
    | Err failure =>
      change (ok (core.result.Result.Err failure, prior, nodeWork) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = completion at tail
      simp only [completion, Result.ok.injEq, Prod.mk.injEq] at tail
      obtain ⟨sameResult, sameState, sameMeter⟩ := tail
      cases sameResult
      cases sameState
      exact invariant.certificate
    | Ok nodeUnit =>
      cases nodeUnit
      change (do let value ← (prior.inspected+1#u16 : Result U16); _) = completion at tail
      obtain ⟨inspected, inspectedCall, tail⟩ := bind_success tail
      have inspectedBound := (Limits.inspected_successor limitsSound (by scalar_tac) inspectedCall).2
      have preparedInvariant : Invariant query { prior with inspected } := by
        simpa using (Push.prepared (established := false) invariant (by simp) inspectedBound)
      refine result_cases tail ?_ ?_
      · intro failure middleCall failed
        change (ok (core.result.Result.Err GeometryRefusal.Capacity, { prior with inspected }, nodeWork) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = completion at failed
        simp only [completion, Result.ok.injEq, Prod.mk.injEq] at failed
        obtain ⟨sameResult, sameState, sameMeter⟩ := failed
        cases sameResult
        cases sameState
        exact preparedInvariant.certificate
      · intro middle middleCall tail
        change (do let value ← kernel.point query.graph query.ray middle nodeWork; _) = completion at tail
        obtain ⟨pair, pointCall, tail⟩ := bind_success tail
        rcases pair with ⟨pointResult, pointWork⟩
        cases pointResult with
        | Err failure =>
          change (ok (core.result.Result.Err failure, { prior with inspected }, pointWork) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = completion at tail
          simp only [completion, Result.ok.injEq, Prod.mk.injEq] at tail
          obtain ⟨sameResult, sameState, sameMeter⟩ := tail
          cases sameResult
          cases sameState
          exact preparedInvariant.certificate
        | Ok point =>
          change (do let value ← (middle-prior.current.interval.lower : Result I128); _) = completion at tail
          obtain ⟨left, leftCall, tail⟩ := bind_success tail
          obtain ⟨right, rightCall, tail⟩ := bind_success tail
          obtain ⟨radius, radiusCall, tail⟩ := bind_success tail
          refine result_cases tail ?_ ?_
          · intro failure rangeCall failed
            change (ok (core.result.Result.Err GeometryRefusal.Capacity, { prior with inspected }, pointWork) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = completion at failed
            simp only [completion, Result.ok.injEq, Prod.mk.injEq] at failed
            obtain ⟨sameResult, sameState, sameMeter⟩ := failed
            cases sameResult
            cases sameState
            exact preparedInvariant.certificate
          · intro bundle rangeCall tail
            rcases bundle with ⟨range, derivative, gradient⟩
            by_cases lowerPositive : range.lower > 0#i128
            · exact Exclusion.advance_excluded facts invariant ratesSound exhausted inspectedBound nodeCall inspectedCall
                middleCall pointCall leftCall rightCall radiusCall rangeCall (Or.inl (by scalar_tac)) actualCall
            · by_cases upperNegative : range.upper < 0#i128
              · exact Exclusion.advance_excluded facts invariant ratesSound exhausted inspectedBound nodeCall inspectedCall
                  middleCall pointCall leftCall rightCall radiusCall rangeCall (Or.inr (by scalar_tac)) actualCall
              · by_cases existing : prior.current.existence = true
                · exact NonExclusion.advance_established facts invariant limitsSound ratesSound exhausted inspectedBound
                    nodeCall inspectedCall middleCall pointCall leftCall rightCall radiusCall rangeCall lowerPositive
                    upperNegative existing actualCall
                · exact EstablishSource.advance_unestablished facts invariant limitsSound ratesSound exhausted inspectedBound
                    nodeCall inspectedCall middleCall pointCall leftCall rightCall radiusCall rangeCall lowerPositive
                    upperNegative existing actualCall

#print axioms advance_sound

end Navier.FreeSurfaceGeometrySource.Advance
