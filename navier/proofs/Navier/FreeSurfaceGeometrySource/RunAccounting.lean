import Navier.FreeSurfaceGeometrySource.RunTotal
import Navier.FreeSurfaceGeometrySource.DriverResources

/-! Whole actual setup/search accounting, including one setup charge. The
external observation-totality premise is explicit; mathematical result safety
for arbitrary observation traces is supplied separately by TraceTermination. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.RunAccounting

open free_surface.geometry Arithmetic SearchMeaning State

theorem charge_post (work : Work) (observations : DriverTotal.ObservationTotal work.cancellation) :
    ∃ returned, Work.charge work = ok returned ∧ returned.2.cancellation = work.cancellation ∧
      Accounting.Bound work.meter returned.2.meter 1 0 0 0 := by
  obtain ⟨observed, observationCall⟩ := observations work.meter
  obtain ⟨pair, meterCall⟩ := MeterTotal.observed_total work.meter observed
  rcases pair with ⟨result, meter⟩
  refine ⟨(result, { work with meter }), ?_, rfl, Accounting.observed_bound observed meterCall⟩
  simp only [Work.charge, observationCall, bind_tc_ok, meterCall]
  rfl

macro "geometry_run_cost_finish" : tactic => `(tactic|
  first
  | (refine ⟨_, rfl, ?_⟩
     apply Accounting.weaken
     · assumption
     all_goals omega))

theorem run_post (query : Query) (limits : free_surface.geometry.Limits) (work : Work)
    (facts : Facts query) (limitsSound : Limits.Sound limits)
    (observations : DriverTotal.ObservationTotal work.cancellation) :
    ∃ returned, search.run query limits work = ok returned ∧
      Accounting.Bound work.meter returned.2.meter 513 128 384 1152 := by
  obtain ⟨chargePair, chargeCall, sameCancellation, chargeBound⟩ := charge_post work observations
  rcases chargePair with ⟨chargeResult, charged⟩
  have chargedObservations : DriverTotal.ObservationTotal charged.cancellation := by
    rw [sameCancellation]
    exact observations
  simp only [search.run, chargeCall, bind_tc_ok]
  cases chargeResult with
  | Err reason => geometry_run_cost_finish
  | Ok unitValue =>
    change ∃ returned, (do let result ← search.initial query; _) = ok returned ∧ _
    obtain ⟨initialResult, initialCall⟩ := InitialTotal.initial_total query
    rw [initialCall, bind_tc_ok]
    cases initialResult with
    | Err failure => geometry_run_cost_finish
    | Ok start =>
      change ∃ returned, (if start.miss then _ else _) = ok returned ∧ _
      have window := Initial.initial_sound facts initialCall
      by_cases missed : start.miss = true
      · rw [if_pos missed]
        geometry_run_cost_finish
      · rw [if_neg missed]
        have windowSound : Initial.WindowSound query start.node := by
          simpa only [missed, Bool.false_eq_true, if_false] using window
        obtain ⟨rateResult, rateCall⟩ := KernelRateTotal.rates_total query.graph query.ray
        rw [rateCall, bind_tc_ok]
        cases rateResult with
        | Err failure => geometry_run_cost_finish
        | Ok rates =>
          change ∃ returned, (do let pair ← (if start.node.existence then ok (true, some start.node.interval) else ok (false, none) : Result (Bool × Option Interval)); _) = ok returned ∧ _
          have ratesSound := Rates.rates_sound facts.graph facts.ray rateCall
          have emptyCall : search.EMPTY = ok {
              interval := { lower := 0#i128, upper := 0#i128 }, depth := 0#u8, existence := false } := by
            simp only [search.EMPTY, fixed.Enclosure.ZERO, fixed.Enclosure.point, bind_tc_ok]
          have rangeCall : core.ops.range.RangeInclusive.new 0#u16 MAX_NODES =
              ok { start := 0#u16, «end» := 128#u16, exhausted := false } := by
            simp only [core.ops.range.RangeInclusive.new, Limits.nodes_constant]
          have seeded := State.seed windowSound (Array.repeat 25#usize {
            interval := { lower := 0#i128, upper := 0#i128 }, depth := 0#u8, existence := false })
          cases bit : start.node.existence with
          | false =>
            simp only [Bool.false_eq_true, if_false, bind_tc_ok, emptyCall, rangeCall]
            have ready : DriverTotal.Ready query (
                { start := 0#u16, «end» := 128#u16, exhausted := false }, charged.meter,
                {
                  current := { start.node with existence := false },
                  «prefix» := start.node.interval.lower,
                  existence := none,
                  stack := Array.repeat 25#usize {
                    interval := { lower := 0#i128, upper := 0#i128 }, depth := 0#u8, existence := false },
                  pending := 0#usize,
                  inspected := 0#u16
                }, none) := by
              constructor
              · exact ⟨rfl, by change (0 : Nat) ≤ 128; decide⟩
              · simpa only [LoopBody.Running, RunTotal.current_bit start.node false bit, bit, Bool.false_eq_true, if_false] using seeded
            obtain ⟨result, loopCall, _, loopCost⟩ := DriverResources.loop_total query limits rates charged.cancellation
              charged.meter _ facts limitsSound ratesSound chargedObservations ready
              (by exact ⟨by simp, Accounting.reflexive _ _ _ _ _⟩)
            have profile := limitsSound.nodes
            have cap := DriverResources.cap loopCost
            have bounded := Accounting.weaken cap (show 4*limits.nodes.val ≤ 512 by omega) profile
              (show 3*limits.nodes.val ≤ 384 by omega) (show 9*limits.nodes.val ≤ 1152 by omega)
            have totalCost := Accounting.transitive chargeBound bounded
            change ∃ returned, (do let result ← search.run_loop _ query.graph query.words query.ray query.requirements limits charged.meter charged.cancellation rates _ none; _) = ok returned ∧ _
            rw [loopCall, bind_tc_ok]
            rcases result with ⟨meter, state, outcome⟩
            cases outcome <;> exact ⟨_, rfl, totalCost⟩
          | true =>
            simp only [if_true, bind_tc_ok, emptyCall, rangeCall]
            have ready : DriverTotal.Ready query (
                { start := 0#u16, «end» := 128#u16, exhausted := false }, charged.meter,
                {
                  current := { start.node with existence := true },
                  «prefix» := start.node.interval.lower,
                  existence := some start.node.interval,
                  stack := Array.repeat 25#usize {
                    interval := { lower := 0#i128, upper := 0#i128 }, depth := 0#u8, existence := false },
                  pending := 0#usize,
                  inspected := 0#u16
                }, none) := by
              constructor
              · exact ⟨rfl, by change (0 : Nat) ≤ 128; decide⟩
              · simpa only [LoopBody.Running, RunTotal.current_bit start.node true bit, bit, if_true] using seeded
            obtain ⟨result, loopCall, _, loopCost⟩ := DriverResources.loop_total query limits rates charged.cancellation
              charged.meter _ facts limitsSound ratesSound chargedObservations ready
              (by exact ⟨by simp, Accounting.reflexive _ _ _ _ _⟩)
            have profile := limitsSound.nodes
            have cap := DriverResources.cap loopCost
            have bounded := Accounting.weaken cap (show 4*limits.nodes.val ≤ 512 by omega) profile
              (show 3*limits.nodes.val ≤ 384 by omega) (show 9*limits.nodes.val ≤ 1152 by omega)
            have totalCost := Accounting.transitive chargeBound bounded
            change ∃ returned, (do let result ← search.run_loop _ query.graph query.words query.ray query.requirements limits charged.meter charged.cancellation rates _ none; _) = ok returned ∧ _
            rw [loopCall, bind_tc_ok]
            rcases result with ⟨meter, state, outcome⟩
            cases outcome <;> exact ⟨_, rfl, totalCost⟩

#print axioms charge_post
#print axioms run_post

end Navier.FreeSurfaceGeometrySource.RunAccounting
