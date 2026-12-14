import Navier.FreeSurfaceGeometrySource.SurvivingTail
import Navier.FreeSurfaceGeometrySource.SurvivingFacts
import Navier.FreeSurfaceGeometrySource.Existence
import Navier.FreeSurfaceGeometrySource.Range
import Navier.FreeSurfaceGeometrySource.Midpoint

/-! The surviving interval branch is bound to the actual emitted transition.
Existence comes from the retained witness or the source endpoint tests. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.NonExclusion

open free_surface.geometry Arithmetic SearchMeaning State

theorem advance_established {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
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
    (established : prior.current.existence = true)
    (called : search.advance query limits rates prior work cancelled = ok (returned, afterSearch, after)) :
    Outcomes.StepSound query returned afterSearch := by
  have physical := SurvivingFacts.interval_facts facts invariant ratesSound middleCall pointCall leftCall rightCall radiusCall rangeCall
  let prepared : search.Search := { prior with existence := some prior.current.interval, inspected }
  have existence : true = true → Exists query prepared.current.interval := fun _ => invariant.current_existence established
  have preparedInvariant : Invariant query prepared := by
    simpa only [prepared, if_true] using
      (Push.prepared (established := true) invariant (fun _ => invariant.current_existence established) inspectedBound)
  let completion : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter) := ok (returned, afterSearch, after)
  simp only [search.advance, if_neg notExhausted, nodeCall, bind_tc_ok] at called
  change (do let value ← (prior.inspected+1#u16 : Result U16); _) = completion at called
  rw [inspectedCall, bind_tc_ok, middleCall] at called
  change (do let value ← kernel.point query.graph query.ray middle nodeWork; _) = completion at called
  rw [pointCall, bind_tc_ok] at called
  change (do let value ← (middle-prior.current.interval.lower : Result I128); _) = completion at called
  rw [leftCall, bind_tc_ok, rightCall, bind_tc_ok, radiusCall, bind_tc_ok, rangeCall] at called
  change (if range.lower > 0#i128 then _ else _) = completion at called
  rw [if_neg lowerNotPositive, if_neg upperNotNegative, if_pos established] at called
  have currentSame : ({ prior.current with existence := true } : search.Node) = prior.current := by
    change search.Node.mk prior.current.interval prior.current.depth true =
      search.Node.mk prior.current.interval prior.current.depth prior.current.existence
    rw [established]
  apply SurvivingTail.tail_sound facts preparedInvariant limitsSound physical.1 existence (fun _ => rfl)
    physical.2.1 physical.2.2.1 physical.2.2.2
  simp only [prepared, currentSame]
  exact called

#print axioms advance_established

end Navier.FreeSurfaceGeometrySource.NonExclusion
