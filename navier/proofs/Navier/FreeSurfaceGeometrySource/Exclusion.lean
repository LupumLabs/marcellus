import Navier.FreeSurfaceGeometrySource.Preservation
import Navier.FreeSurfaceGeometrySource.Outcomes
import Navier.FreeSurfaceGeometrySource.Range
import Navier.FreeSurfaceGeometrySource.Midpoint

/-! The actual exclusion branch extends the proved prefix, then either proves
a full-domain miss or pops a source-read pending sibling. The literal branch
below is checked against the emitted transition, not substituted for it. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Exclusion

open free_surface.geometry Arithmetic SearchMeaning State

private theorem continuation_sound {query : Query} {prior afterSearch : search.Search}
    {work after : Meter} {inspected : U16}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (invariant : Invariant query prior) (excluded : Excluded query prior.current.interval)
    (inspectedBound : inspected.val ≤ 128)
    (called : (if prior.current.existence then
        ok (core.result.Result.Err GeometryRefusal.Capacity, { prior with inspected }, work)
      else if prior.pending = 0#usize then
        ok (core.result.Result.Ok (some Outcome.Miss), { prior with «prefix» := prior.current.interval.upper, inspected }, work)
      else do
        let position ← prior.pending-1#usize
        let node ← Array.index_usize prior.stack position
        if node.interval.lower != prior.current.interval.upper then
          ok (core.result.Result.Err GeometryRefusal.Capacity,
            { prior with current := node, «prefix» := prior.current.interval.upper, pending := position, inspected }, work)
        else
          ok (core.result.Result.Ok none,
            { prior with current := node, «prefix» := prior.current.interval.upper, pending := position, inspected }, work)) =
      (ok (returned, afterSearch, after) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter))) :
    Outcomes.StepSound query returned afterSearch := by
  by_cases existsBit : prior.current.existence = true
  · obtain ⟨parameter, within, root⟩ := invariant.current_existence existsBit
    exact False.elim (excluded parameter within root)
  · rw [if_neg existsBit] at called
    by_cases nonePending : prior.pending = 0#usize
    · simp only [if_pos nonePending, Result.ok.injEq, Prod.mk.injEq] at called
      obtain ⟨sameResult, sameState, sameMeter⟩ := called
      cases sameResult
      cases sameState
      change Miss query
      exact Preservation.miss_after_exclusion invariant excluded (by scalar_tac)
    · rw [if_neg nonePending] at called
      have hasPending : 0 < prior.pending.val := by scalar_tac
      obtain ⟨position, positionCall, positionValue⟩ := spec_imp_exists
        (Usize.sub_spec (x := prior.pending) (y := 1#usize) (by scalar_tac))
      have exactPosition : position.val = prior.pending.val-1 := by scalar_tac
      have positionBound : position.val < 25 := by have bounded := invariant.pending_bound; omega
      rw [positionCall, bind_tc_ok, Stack.read prior.stack position positionBound, bind_tc_ok] at called
      let node := Stack.entry prior.stack ⟨position.val, positionBound⟩
      change (if node.interval.lower != prior.current.interval.upper then _ else _) =
        (ok (returned, afterSearch, after) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) at called
      by_cases mismatch : node.interval.lower != prior.current.interval.upper
      · simp only [if_pos mismatch, Result.ok.injEq, Prod.mk.injEq] at called
        obtain ⟨sameResult, sameState, sameMeter⟩ := called
        cases sameResult
        cases sameState
        change Certificate query _
        have earlier : PrefixFree query prior.current.interval.lower := by
          rw [invariant.current_prefix]
          exact invariant.certificate.prefix_free
        exact {
          prefix_nonnegative := invariant.current_bounds.1.trans invariant.current_bounds.2.1
          prefix_within := invariant.current_bounds.2.2
          prefix_free := Signs.prefix_extend earlier excluded
          saved := invariant.certificate.saved }
      · simp only [if_neg mismatch, Result.ok.injEq, Prod.mk.injEq] at called
        obtain ⟨sameResult, sameState, sameMeter⟩ := called
        cases sameResult
        cases sameState
        have matching : node.interval.lower = prior.current.interval.upper := by scalar_tac
        exact Preservation.pop_after_exclusion invariant excluded hasPending exactPosition
          (Stack.read prior.stack position positionBound) matching inspectedBound

theorem advance_excluded {query : Query} {limits : Limits} {rates : kernel.Rates}
    {prior afterSearch : search.Search} {work nodeWork pointWork after : Meter}
    {cancelled : Bool} {inspected : U16} {middle left right radius : I128}
    {point : kernel.Point} {range derivative : Interval} {gradient : Array Interval 2#usize}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (facts : Facts query) (invariant : Invariant query prior) (ratesSound : Rates.Sound query.graph query.words rates)
    (notExhausted : ¬prior.inspected >= limits.nodes) (inspectedBound : inspected.val ≤ 128)
    (nodeCall : Meter.node work cancelled = ok (.Ok (), nodeWork))
    (inspectedCall : (prior.inspected+1#u16 : Result U16) = ok inspected)
    (middleCall : fixed.Enclosure.midpoint prior.current.interval = ok (.Ok middle))
    (pointCall : kernel.point query.graph query.ray middle nodeWork = ok (.Ok point, pointWork))
    (leftCall : (middle-prior.current.interval.lower : Result I128) = ok left)
    (rightCall : (prior.current.interval.upper-middle : Result I128) = ok right)
    (radiusCall : fixed.maximum left right = ok radius)
    (rangeCall : kernel.over_interval point radius rates = ok (.Ok (range, derivative, gradient)))
    (separated : 0 < range.lower.val ∨ range.upper.val < 0)
    (called : search.advance query limits rates prior work cancelled = ok (returned, afterSearch, after)) :
    Outcomes.StepSound query returned afterSearch := by
  have middleBetween := Midpoint.midpoint_between invariant.current_bounds.2.1 middleCall
  have enclosed : ∀ parameter, In prior.current.interval parameter →
      Contains range (Meaning.clearance query.graph query.words parameter) := by
    intro parameter within
    have close := (Midpoint.selected_radius middleBetween leftCall rightCall radiusCall within).2
    exact (Range.over_interval_encloses facts.graph facts.ray ratesSound pointCall close rangeCall).1
  have excluded := Signs.excludes_range enclosed separated
  let completion : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter) :=
    ok (returned, afterSearch, after)
  simp only [search.advance, if_neg notExhausted, nodeCall, bind_tc_ok] at called
  change (do let value ← (prior.inspected+1#u16 : Result U16); _) = completion at called
  rw [inspectedCall, bind_tc_ok, middleCall] at called
  change (do let value ← kernel.point query.graph query.ray middle nodeWork; _) = completion at called
  rw [pointCall, bind_tc_ok] at called
  change (do let value ← (middle-prior.current.interval.lower : Result I128); _) = completion at called
  rw [leftCall, bind_tc_ok, rightCall, bind_tc_ok, radiusCall, bind_tc_ok, rangeCall] at called
  change (if range.lower > 0#i128 then _ else _) = completion at called
  by_cases lowerPositive : range.lower > 0#i128
  · rw [if_pos lowerPositive] at called
    exact continuation_sound invariant excluded inspectedBound called
  · rw [if_neg lowerPositive] at called
    have upperNegative : range.upper < 0#i128 := by rcases separated with impossible | negative <;> scalar_tac
    rw [if_pos upperNegative] at called
    exact continuation_sound invariant excluded inspectedBound called

#print axioms advance_excluded

end Navier.FreeSurfaceGeometrySource.Exclusion
