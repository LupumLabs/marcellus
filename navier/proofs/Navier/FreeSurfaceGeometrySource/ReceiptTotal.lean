import Navier.FreeSurfaceGeometrySource.RunAccounting

/-! The actual check leaf returns a receipt for the same immutable query with
sound outcome and representable per-check counter differences. Observation
totality stays an explicit outer seam, rather than a native atomic theorem. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.ReceiptTotal

open free_surface.geometry Arithmetic SearchMeaning

theorem check_total (query : Query) (limits : free_surface.geometry.Limits) (work : Work)
    (facts : Facts query) (limitsSound : Limits.Sound limits)
    (observations : DriverTotal.ObservationTotal work.cancellation) :
    ∃ returned, search.check query limits work = ok returned ∧ returned.1.query = query ∧
      Outcomes.Sound query returned.1.outcome ∧
      returned.1.statistics.batches.val ≤ 513 ∧ returned.1.statistics.nodes.val ≤ 128 ∧
      returned.1.statistics.point_bundles.val ≤ 384 ∧ returned.1.statistics.phase_calls.val ≤ 1152 := by
  obtain ⟨pair, runCall, cost⟩ := RunAccounting.run_post query limits work facts limitsSound observations
  rcases pair with ⟨outcome, after⟩
  obtain ⟨samePair, sameCall, sound⟩ := RunTotal.run_total query limits work facts limitsSound observations
  rw [runCall] at sameCall
  cases sameCall
  rcases cost with ⟨_, batchCost, nodeCost, pointCost, phaseCost⟩
  obtain ⟨batches, batchCall, batchValue⟩ := spec_imp_exists
    (U32.sub_spec (x := after.meter.statistics.batches) (y := work.meter.statistics.batches) batchCost.1)
  obtain ⟨nodes, nodeCall, nodeValue⟩ := spec_imp_exists
    (U32.sub_spec (x := after.meter.statistics.nodes) (y := work.meter.statistics.nodes) nodeCost.1)
  obtain ⟨points, pointCall, pointValue⟩ := spec_imp_exists
    (U32.sub_spec (x := after.meter.statistics.point_bundles) (y := work.meter.statistics.point_bundles) pointCost.1)
  obtain ⟨phases, phaseCall, phaseValue⟩ := spec_imp_exists
    (U32.sub_spec (x := after.meter.statistics.phase_calls) (y := work.meter.statistics.phase_calls) phaseCost.1)
  refine ⟨({ query, outcome, statistics := { batches, nodes, point_bundles := points, phase_calls := phases } }, after),
    ?_, rfl, sound, ?_, ?_, ?_, ?_⟩
  · simp only [search.check, runCall, bind_tc_ok]
    change (do let value ← (after.meter.statistics.batches-work.meter.statistics.batches : Result U32); _) = _
    rw [batchCall, bind_tc_ok, nodeCall, bind_tc_ok, pointCall, bind_tc_ok, phaseCall, bind_tc_ok]
  all_goals simp only [Accounting.Counter] at batchCost nodeCost pointCost phaseCost
  all_goals scalar_tac

#print axioms check_total

end Navier.FreeSurfaceGeometrySource.ReceiptTotal
