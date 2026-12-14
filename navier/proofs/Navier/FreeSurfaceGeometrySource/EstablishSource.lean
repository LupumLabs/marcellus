import Navier.FreeSurfaceGeometrySource.SurvivingTail
import Navier.FreeSurfaceGeometrySource.SurvivingFacts
import Navier.FreeSurfaceGeometrySource.Existence
import Navier.FreeSurfaceGeometrySource.FlagCalls
import Navier.FreeSurfaceGeometrySource.Range
import Navier.FreeSurfaceGeometrySource.Midpoint

/-! The surviving interval branch is bound to the actual emitted transition.
Existence comes from the retained witness or the source endpoint tests. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.EstablishSource

open free_surface.geometry Arithmetic SearchMeaning State

theorem advance_unestablished {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {prior afterSearch : search.Search} {work nodeWork pointWork after : Meter}
    {cancelled : Bool} {inspected : U16} {middle left right radius : I128}
    {point : kernel.Point} {range derivative : Interval} {gradient : Array Interval 2#usize}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (facts : Facts query) (invariant : Invariant query prior) (limitsSound : Limits.Sound limits)
    (ratesSound : Rates.Sound query.graph query.words rates)
    (notExhausted : ¬prior.inspected >= limits.nodes) (inspectedBound : inspected.val ≤ 128)
    (nodeCall : Meter.node work cancelled = ok (.Ok (), nodeWork))
    (inspectedCall : (prior.inspected+1#u16 : Result U16) = ok inspected)
    (middleCall : fixed.Enclosure.midpoint prior.current.interval = ok (.Ok middle))
    (pointCall : kernel.point query.graph query.ray middle nodeWork = ok (.Ok point, pointWork))
    (leftCall : (middle-prior.current.interval.lower : Result I128) = ok left)
    (rightCall : (prior.current.interval.upper-middle : Result I128) = ok right)
    (radiusCall : fixed.maximum left right = ok radius)
    (rangeCall : kernel.over_interval point radius rates = ok (.Ok (range, derivative, gradient)))
    (lowerNotPositive : ¬range.lower > 0#i128) (upperNotNegative : ¬range.upper < 0#i128)
    (notEstablished : ¬prior.current.existence = true)
    (called : search.advance query limits rates prior work cancelled = ok (returned, afterSearch, after)) :
    Outcomes.StepSound query returned afterSearch := by
  have physical := SurvivingFacts.interval_facts facts invariant ratesSound middleCall pointCall leftCall rightCall radiusCall rangeCall
  have beforeInvariant : Invariant query { prior with inspected } := by
    simpa using (Push.prepared (established := false) invariant (by simp) inspectedBound)
  let completion : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter) := ok (returned, afterSearch, after)
  simp only [search.advance, if_neg notExhausted, nodeCall, bind_tc_ok] at called
  change (do let value ← (prior.inspected+1#u16 : Result U16); _) = completion at called
  rw [inspectedCall, bind_tc_ok, middleCall] at called
  change (do let value ← kernel.point query.graph query.ray middle nodeWork; _) = completion at called
  rw [pointCall, bind_tc_ok] at called
  change (do let value ← (middle-prior.current.interval.lower : Result I128); _) = completion at called
  rw [leftCall, bind_tc_ok, rightCall, bind_tc_ok, radiusCall, bind_tc_ok, rangeCall] at called
  change (if range.lower > 0#i128 then _ else _) = completion at called
  rw [if_neg lowerNotPositive, if_neg upperNotNegative, if_neg notEstablished] at called
  obtain ⟨pair, firstCall, tail⟩ := Flow.bind_success called
  rcases pair with ⟨firstResult, firstWork⟩
  cases firstResult with
  | Err failure =>
    change (ok (core.result.Result.Err failure, { prior with inspected }, firstWork) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = completion at tail
    simp only [completion, Result.ok.injEq, Prod.mk.injEq] at tail
    obtain ⟨sameResult, sameState, sameMeter⟩ := tail
    cases sameResult
    cases sameState
    exact beforeInvariant.certificate
  | Ok first =>
    change (do let value ← kernel.point query.graph query.ray prior.current.interval.upper firstWork; _) = completion at tail
    obtain ⟨pair, lastCall, tail⟩ := Flow.bind_success tail
    rcases pair with ⟨lastResult, lastWork⟩
    cases lastResult with
    | Err failure =>
      change (ok (core.result.Result.Err failure, { prior with inspected }, lastWork) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = completion at tail
      simp only [completion, Result.ok.injEq, Prod.mk.injEq] at tail
      obtain ⟨sameResult, sameState, sameMeter⟩ := tail
      cases sameResult
      cases sameState
      exact beforeInvariant.certificate
    | Ok last =>
      change (do let value ← (if first.clearance.lower = 0#i128 then
        ok (decide (first.clearance.upper = 0#i128)) else ok false : Result Bool); _) = completion at tail
      obtain ⟨firstZero, firstZeroCall, tail⟩ := Flow.bind_success tail
      obtain ⟨lastZero, lastZeroCall, tail⟩ := Flow.bind_success tail
      obtain ⟨middleZero, middleZeroCall, tail⟩ := Flow.bind_success tail
      obtain ⟨crossed, crossingCall, tail⟩ := Flow.bind_success tail
      obtain ⟨established, joinedCall, tail⟩ := Flow.bind_success tail
      have existence : established = true → Exists query prior.current.interval :=
        FlagCalls.establishes (query := query) (interval := prior.current.interval) (parameter := middle)
          invariant.current_bounds.2.1 physical.1
          (Point.point_encloses (words := query.words) facts.graph.decoded facts.ray firstCall).1
          (Point.point_encloses (words := query.words) facts.graph.decoded facts.ray lastCall).1
          physical.2.1 firstZeroCall lastZeroCall middleZeroCall crossingCall joinedCall
      obtain ⟨saved, savedCall, tail⟩ := Flow.bind_success tail
      have savedValue : saved = if established then some prior.current.interval else prior.existence := by
        exact FlagCalls.saved_value savedCall
      let prepared : search.Search := { prior with existence := saved, inspected }
      have preparedInvariant : Invariant query prepared := by
        simpa only [prepared, savedValue] using (Push.prepared invariant existence inspectedBound)
      have recorded : established = true → prepared.existence = some prepared.current.interval := by
        intro bit
        simp only [prepared, savedValue, bit, if_true]
      apply SurvivingTail.tail_sound facts preparedInvariant limitsSound physical.1 existence recorded
        physical.2.1 physical.2.2.1 physical.2.2.2
      exact tail

#print axioms advance_unestablished

end Navier.FreeSurfaceGeometrySource.EstablishSource
