import Navier.FreeSurfaceGeometrySource.AdvanceTotal
import Navier.FreeSurfaceGeometrySource.KernelAccounting
import Navier.FreeSurfaceGeometrySource.TailControl

/-! Actual node-transition accounting and progress. A continuing call increases
the inspection counter by one; the exhausted entry branch performs no metered
work. Every numerical refusal keeps the partial work already spent. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdvanceAccounting

open free_surface.geometry Arithmetic State

abbrev Returned := core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter

def Continued (before : search.Search) (returned : Returned) : Prop :=
  returned.1 = .Ok none → returned.2.1.inspected.val = before.inspected.val+1

macro "geometry_transition_finish" : tactic => `(tactic|
  first
  | (with_reducible refine ⟨_, rfl, ?_, ?_⟩
     · first
       | exact Accounting.reflexive _ _ _ _ _
       | (apply Accounting.weaken
          · assumption
          all_goals omega)
     · intro impossible
       first
       | cases impossible
       | assumption))

private theorem excluded_post (state : search.Search) (meter : Meter) (inspected : U16)
    (bounded : state.pending.val ≤ 25) :
    ∃ returned, (if state.current.existence then
        ok (core.result.Result.Err GeometryRefusal.Capacity, { state with inspected }, meter)
      else if state.pending = 0#usize then
        ok (core.result.Result.Ok (some Outcome.Miss),
          { state with «prefix» := state.current.interval.upper, inspected }, meter)
      else do
        let pending ← state.pending-1#usize
        let node ← Array.index_usize state.stack pending
        if node.interval.lower != state.current.interval.upper then
          ok (core.result.Result.Err GeometryRefusal.Capacity,
            { state with current := node, «prefix» := state.current.interval.upper, pending, inspected }, meter)
        else ok (core.result.Result.Ok none,
          { state with current := node, «prefix» := state.current.interval.upper, pending, inspected }, meter)) =
        (ok returned : Result Returned) ∧ returned.2.1.inspected = inspected ∧ returned.2.2 = meter := by
  by_cases existing : state.current.existence = true
  · rw [if_pos existing]
    exact ⟨_, rfl, rfl, rfl⟩
  · rw [if_neg existing]
    by_cases empty : state.pending = 0#usize
    · rw [if_pos empty]
      exact ⟨_, rfl, rfl, rfl⟩
    · rw [if_neg empty]
      obtain ⟨pending, node, pendingCall, nodeCall⟩ := AdvanceArithmetic.pop_total state bounded empty
      rw [pendingCall, bind_tc_ok, nodeCall, bind_tc_ok]
      split <;> exact ⟨_, rfl, rfl, rfl⟩

theorem advance_post (query : Query) (limits : free_surface.geometry.Limits) (rates : kernel.Rates)
    (state : search.Search) (meter : Meter) (cancelled : Bool)
    (invariant : Invariant query state) (limitsSound : Limits.Sound limits) :
    ∃ returned, search.advance query limits rates state meter cancelled = ok returned ∧
      Accounting.Bound meter returned.2.2 4 1 3 9 ∧ Continued state returned := by
  by_cases exhausted : state.inspected >= limits.nodes
  · simp only [search.advance, if_pos exhausted, search.unresolved, bind_tc_ok]
    geometry_transition_finish
  · obtain ⟨inspected, inspectedCall⟩ := AdvanceArithmetic.inspected_total limitsSound exhausted
    have inspectedValue := (Limits.inspected_successor limitsSound (by scalar_tac) inspectedCall).1
    obtain ⟨nodePair, nodeCall⟩ := MeterTotal.node_total meter cancelled
    rcases nodePair with ⟨nodeResult, nodeMeter⟩
    have nodeBound := Accounting.node_bound cancelled nodeCall
    simp only [search.advance, if_neg exhausted, nodeCall, bind_tc_ok]
    cases nodeResult with
    | Err failure => geometry_transition_finish
    | Ok unitValue =>
      change ∃ returned, (do let value ← (state.inspected+1#u16 : Result U16); _) = ok returned ∧ _
      rw [inspectedCall, bind_tc_ok]
      obtain ⟨middleResult, middleCall⟩ := IntervalSimpleTotal.midpoint_total state.current.interval
      rw [middleCall, bind_tc_ok]
      cases middleResult with
      | Err failure => geometry_transition_finish
      | Ok middle =>
        change ∃ returned, (do let pair ← kernel.point query.graph query.ray middle nodeMeter; _) = ok returned ∧ _
        obtain ⟨pointPair, pointCall, pointCost⟩ := KernelAccounting.point_post query.graph query.ray middle nodeMeter
        rcases pointPair with ⟨pointResult, pointMeter⟩
        have middleBound := Accounting.transitive nodeBound pointCost
        rw [pointCall, bind_tc_ok]
        cases pointResult with
        | Err failure => geometry_transition_finish
        | Ok point =>
          change ∃ returned, (do let value ← (middle-state.current.interval.lower : Result I128); _) = ok returned ∧ _
          obtain ⟨left, right, leftCall, rightCall⟩ := AdvanceArithmetic.radius_total invariant middleCall
          obtain ⟨radius, radiusCall⟩ := FixedTotal.maximum_total left right
          rw [leftCall, bind_tc_ok, rightCall, bind_tc_ok, radiusCall, bind_tc_ok]
          obtain ⟨rangeResult, rangeCall⟩ := KernelBoxTotal.over_interval_total point radius rates
          rw [rangeCall, bind_tc_ok]
          cases rangeResult with
          | Err failure => geometry_transition_finish
          | Ok bundle =>
            rcases bundle with ⟨range, derivative, gradient⟩
            change ∃ returned, (if range.lower > 0#i128 then _ else _) = ok returned ∧ _
            by_cases positive : range.lower > 0#i128
            · rw [if_pos positive]
              obtain ⟨returned, called, sameInspected, sameMeter⟩ :=
                excluded_post state pointMeter inspected invariant.pending_bound
              refine ⟨returned, called, ?_, ?_⟩
              · rw [sameMeter]
                exact Accounting.weaken middleBound (by decide) (by decide) (by decide) (by decide)
              · intro _
                rw [sameInspected]
                exact inspectedValue
            · rw [if_neg positive]
              by_cases negative : range.upper < 0#i128
              · rw [if_pos negative]
                obtain ⟨returned, called, sameInspected, sameMeter⟩ :=
                  excluded_post state pointMeter inspected invariant.pending_bound
                refine ⟨returned, called, ?_, ?_⟩
                · rw [sameMeter]
                  exact Accounting.weaken middleBound (by decide) (by decide) (by decide) (by decide)
                · intro _
                  rw [sameInspected]
                  exact inspectedValue
              · rw [if_neg negative]
                by_cases existing : state.current.existence = true
                · rw [if_pos existing]
                  obtain ⟨returned, called, sameInspected, sameMeter⟩ := TailControl.tail_post query limits state.current
                    { state with existence := some state.current.interval, inspected } pointMeter middle
                    point derivative gradient limitsSound
                  refine ⟨returned, called, ?_, ?_⟩
                  · rw [sameMeter]
                    exact Accounting.weaken middleBound (by decide) (by decide) (by decide) (by decide)
                  · intro _
                    rw [sameInspected]
                    exact inspectedValue
                · rw [if_neg existing]
                  obtain ⟨firstPair, firstCall, firstCost⟩ := KernelAccounting.point_post query.graph query.ray
                    state.current.interval.lower pointMeter
                  rcases firstPair with ⟨firstResult, firstMeter⟩
                  have firstBound := Accounting.transitive middleBound firstCost
                  rw [firstCall, bind_tc_ok]
                  cases firstResult with
                  | Err failure => geometry_transition_finish
                  | Ok first =>
                    change ∃ returned, (do let pair ← kernel.point query.graph query.ray state.current.interval.upper firstMeter; _) = ok returned ∧ _
                    obtain ⟨lastPair, lastCall, lastCost⟩ := KernelAccounting.point_post query.graph query.ray
                      state.current.interval.upper firstMeter
                    rcases lastPair with ⟨lastResult, lastMeter⟩
                    have lastBound := Accounting.transitive firstBound lastCost
                    rw [lastCall, bind_tc_ok]
                    cases lastResult with
                    | Err failure => geometry_transition_finish
                    | Ok last =>
                      change ∃ returned, (do let value ← (if first.clearance.lower = 0#i128 then
                        ok (decide (first.clearance.upper = 0#i128)) else ok false : Result Bool); _) = ok returned ∧ _
                      obtain ⟨firstZero, firstZeroCall⟩ := FlagTotal.zero_total first.clearance
                      obtain ⟨lastZero, lastZeroCall⟩ := FlagTotal.zero_total last.clearance
                      obtain ⟨middleZero, middleZeroCall⟩ := FlagTotal.zero_total point.clearance
                      obtain ⟨crossed, crossedCall⟩ := FlagTotal.crossing_total first.clearance last.clearance
                      rw [firstZeroCall, bind_tc_ok, lastZeroCall, bind_tc_ok, middleZeroCall,
                        bind_tc_ok, crossedCall, bind_tc_ok]
                      obtain ⟨established, establishedCall⟩ := FlagTotal.joined_total firstZero lastZero middleZero crossed
                      rw [establishedCall, bind_tc_ok]
                      obtain ⟨saved, savedCall⟩ := FlagTotal.saved_total established state.current.interval state.existence
                      rw [savedCall, bind_tc_ok]
                      obtain ⟨returned, called, sameInspected, sameMeter⟩ := TailControl.tail_post query limits
                        { state.current with existence := established } { state with existence := saved, inspected }
                        lastMeter middle point derivative gradient limitsSound
                      refine ⟨returned, called, ?_, ?_⟩
                      · rw [sameMeter]
                        exact lastBound
                      · intro _
                        rw [sameInspected]
                        exact inspectedValue

def active (state : search.Search) (limits : free_surface.geometry.Limits) : Nat :=
  if state.inspected >= limits.nodes then 0 else 1

theorem bound_and_progress {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {state next : search.Search} {meter after : Meter} {cancelled : Bool}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (invariant : Invariant query state) (limitsSound : Limits.Sound limits)
    (called : search.advance query limits rates state meter cancelled = ok (returned, next, after)) :
    Accounting.Bound meter after (4*active state limits) (active state limits)
      (3*active state limits) (9*active state limits) ∧
      (returned = .Ok none → next.inspected.val = state.inspected.val+1) := by
  obtain ⟨triple, exactCall, cost, progress⟩ := advance_post query limits rates state meter cancelled invariant limitsSound
  rw [called] at exactCall
  cases exactCall
  by_cases exhausted : state.inspected >= limits.nodes
  · simp only [search.advance, if_pos exhausted, search.unresolved, bind_tc_ok,
      Result.ok.injEq, Prod.mk.injEq] at called
    rcases called with ⟨_, _, sameMeter⟩
    cases sameMeter
    simp only [active, if_pos exhausted, Nat.mul_zero]
    exact ⟨Accounting.reflexive _ _ _ _ _, progress⟩
  · simp only [active, if_neg exhausted, Nat.mul_one]
    exact ⟨cost, progress⟩

#print axioms advance_post
#print axioms bound_and_progress

end Navier.FreeSurfaceGeometrySource.AdvanceAccounting
