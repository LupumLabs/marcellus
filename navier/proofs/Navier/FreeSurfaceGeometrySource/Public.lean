import Navier.FreeSurfaceGeometrySource.ReceiptTotal

/-! The actual public immutable-query wrapper delegates to the same proved
checker. The observation-totality premise concerns the external read only;
native observation traces and host publication remain separate obligations. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Public

open free_surface.geometry SearchMeaning

theorem check_total (query : Query) (limits : free_surface.geometry.Limits) (work : Work)
    (facts : Facts query) (limitsSound : Limits.Sound limits)
    (observations : DriverTotal.ObservationTotal work.cancellation) :
    ∃ returned, Query.check query limits work = ok returned ∧ returned.1.query = query ∧
      Outcomes.Sound query returned.1.outcome ∧
      returned.1.statistics.batches.val ≤ 513 ∧ returned.1.statistics.nodes.val ≤ 128 ∧
      returned.1.statistics.point_bundles.val ≤ 384 ∧ returned.1.statistics.phase_calls.val ≤ 1152 := by
  simpa only [Query.check] using ReceiptTotal.check_total query limits work facts limitsSound observations

#print axioms check_total

end Navier.FreeSurfaceGeometrySource.Public
