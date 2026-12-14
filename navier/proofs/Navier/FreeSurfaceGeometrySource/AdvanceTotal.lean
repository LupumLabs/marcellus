import Navier.FreeSurfaceGeometrySource.AdvanceArithmetic
import Navier.FreeSurfaceGeometrySource.KernelPointTotal
import Navier.FreeSurfaceGeometrySource.TailTotal
import Navier.FreeSurfaceGeometrySource.FlagTotal

/-! Typed termination of the actual pure node transition, for every admitted
limit/search state and every independent cancellation observation. Checked
arithmetic refusals are normal results, without a successful-call premise. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdvanceTotal

open free_surface.geometry Arithmetic State TotalFlow

private theorem excluded_total (state : search.Search) (meter : Meter) (inspected : U16)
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
        (ok returned : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) := by
  by_cases existing : state.current.existence = true
  · rw [if_pos existing]
    exact ⟨_, rfl⟩
  · rw [if_neg existing]
    by_cases empty : state.pending = 0#usize
    · rw [if_pos empty]
      exact ⟨_, rfl⟩
    · rw [if_neg empty]
      obtain ⟨pending, node, pendingCall, nodeCall⟩ := AdvanceArithmetic.pop_total state bounded empty
      rw [pendingCall, bind_tc_ok, nodeCall, bind_tc_ok]
      split <;> exact ⟨_, rfl⟩

theorem advance_total (query : Query) (limits : free_surface.geometry.Limits) (rates : kernel.Rates)
    (state : search.Search) (meter : Meter) (cancelled : Bool)
    (invariant : Invariant query state) (limitsSound : Limits.Sound limits) :
    ∃ returned, search.advance query limits rates state meter cancelled = ok returned := by
  by_cases exhausted : state.inspected >= limits.nodes
  · simp [search.advance, exhausted, search.unresolved]
  · obtain ⟨inspected, inspectedCall⟩ := AdvanceArithmetic.inspected_total limitsSound exhausted
    obtain ⟨nodePair, nodeCall⟩ := MeterTotal.node_total meter cancelled
    rcases nodePair with ⟨nodeResult, nodeMeter⟩
    simp only [search.advance, if_neg exhausted, nodeCall, bind_tc_ok]
    cases nodeResult with
    | Err failure => exact ⟨_, rfl⟩
    | Ok unitValue =>
      change ∃ returned, (do let value ← (state.inspected+1#u16 : Result U16); _) = ok returned
      rw [inspectedCall, bind_tc_ok]
      obtain ⟨middleResult, middleCall⟩ := IntervalSimpleTotal.midpoint_total state.current.interval
      rw [middleCall, bind_tc_ok]
      cases middleResult with
      | Err failure => exact ⟨_, rfl⟩
      | Ok middle =>
        change ∃ returned, (do let pair ← kernel.point query.graph query.ray middle nodeMeter; _) = ok returned
        obtain ⟨pointPair, pointCall⟩ := KernelPointTotal.point_total query.graph query.ray middle nodeMeter
        rcases pointPair with ⟨pointResult, pointMeter⟩
        rw [pointCall, bind_tc_ok]
        cases pointResult with
        | Err failure => exact ⟨_, rfl⟩
        | Ok point =>
          change ∃ returned, (do let value ← (middle-state.current.interval.lower : Result I128); _) = ok returned
          obtain ⟨left, right, leftCall, rightCall⟩ := AdvanceArithmetic.radius_total invariant middleCall
          obtain ⟨radius, radiusCall⟩ := FixedTotal.maximum_total left right
          rw [leftCall, bind_tc_ok, rightCall, bind_tc_ok, radiusCall, bind_tc_ok]
          obtain ⟨rangeResult, rangeCall⟩ := KernelBoxTotal.over_interval_total point radius rates
          rw [rangeCall, bind_tc_ok]
          cases rangeResult with
          | Err failure => exact ⟨_, rfl⟩
          | Ok bundle =>
            rcases bundle with ⟨range, derivative, gradient⟩
            change ∃ returned, (if range.lower > 0#i128 then _ else _) = ok returned
            by_cases positive : range.lower > 0#i128
            · rw [if_pos positive]
              exact excluded_total state pointMeter inspected invariant.pending_bound
            · rw [if_neg positive]
              by_cases negative : range.upper < 0#i128
              · rw [if_pos negative]
                exact excluded_total state pointMeter inspected invariant.pending_bound
              · rw [if_neg negative]
                by_cases existing : state.current.existence = true
                · rw [if_pos existing]
                  exact TailTotal.tail_total query limits state.current
                    { state with existence := some state.current.interval, inspected } pointMeter middle
                    point derivative gradient limitsSound
                · rw [if_neg existing]
                  obtain ⟨firstPair, firstCall⟩ := KernelPointTotal.point_total query.graph query.ray
                    state.current.interval.lower pointMeter
                  rcases firstPair with ⟨firstResult, firstMeter⟩
                  rw [firstCall, bind_tc_ok]
                  cases firstResult with
                  | Err failure => exact ⟨_, rfl⟩
                  | Ok first =>
                    change ∃ returned, (do let pair ← kernel.point query.graph query.ray state.current.interval.upper firstMeter; _) = ok returned
                    obtain ⟨lastPair, lastCall⟩ := KernelPointTotal.point_total query.graph query.ray
                      state.current.interval.upper firstMeter
                    rcases lastPair with ⟨lastResult, lastMeter⟩
                    rw [lastCall, bind_tc_ok]
                    cases lastResult with
                    | Err failure => exact ⟨_, rfl⟩
                    | Ok last =>
                      change ∃ returned, (do let value ← (if first.clearance.lower = 0#i128 then
                        ok (decide (first.clearance.upper = 0#i128)) else ok false : Result Bool); _) = ok returned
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
                      exact TailTotal.tail_total query limits { state.current with existence := established }
                        { state with existence := saved, inspected } lastMeter middle point derivative gradient limitsSound

#print axioms advance_total

end Navier.FreeSurfaceGeometrySource.AdvanceTotal
