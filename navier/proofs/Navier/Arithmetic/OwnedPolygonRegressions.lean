import Navier.Arithmetic.OwnedPolygon

/-! Named capture, storage, seam and guard-credit regressions for actual normal returns. -/

namespace Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions

open Aeneas Aeneas.Std Result
open NavierArithmeticSource
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192

theorem unpaid_capture_avoids_geometry (bound : PolygonBound) (budget : PolygonCaptureBudget)
    (empty : budget.remaining = 0#usize) :
    PolygonBound.capture bound budget = ok (.Err .Exhausted, budget) :=
  OwnedPolygon.capture_exhausted bound budget empty

theorem active_source_roundtrip (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget updated : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound budget = ok (.Ok owned, updated)) :
    OwnedPolygonBound.impl.source owned = ok bound.source :=
  OwnedPolygon.source_slice bound owned admitted (OwnedPolygon.capture_returned bound admitted budget updated owned actual).1

theorem original_inherited_radius (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget updated : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound budget = ok (.Ok owned, updated)) :
    owned.inherited = bound.inherited :=
  (OwnedPolygon.capture_returned bound admitted budget updated owned actual).1.inherited

theorem all_absolute_history_slots (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget updated : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound budget = ok (.Ok owned, updated)) :
    owned.charges = bound.charges ∧ owned.radii = bound.radii ∧ owned.cuts = bound.cuts := by
  have same := (OwnedPolygon.capture_returned bound admitted budget updated owned actual).1
  exact ⟨same.charges, same.radii, same.cuts⟩

theorem original_rates_and_counts (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget updated : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound budget = ok (.Ok owned, updated)) :
    owned.rates = bound.rates ∧ owned.cells = Slice.len bound.source ∧ owned.count = Slice.len bound.slabs := by
  have same := (OwnedPolygon.capture_returned bound admitted budget updated owned actual).1
  exact ⟨same.rates, same.cells, same.count⟩

theorem original_endpoints_and_durations (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget updated : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound budget = ok (.Ok owned, updated)) :
    OwnedPolygon.SlabsCopied bound owned.slabs bound.slabs.val.length :=
  (OwnedPolygon.capture_returned bound admitted budget updated owned actual).1.slabs

theorem single_capture_credit (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget updated : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound budget = ok (.Ok owned, updated)) :
    updated.remaining.val + 1 = budget.remaining.val :=
  (OwnedPolygon.capture_returned bound admitted budget updated owned actual).2

theorem exact_first_unresolved_or_refusal (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (capture afterCapture : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound capture = ok (.Ok owned, afterCapture))
    (cell : Std.Usize) (threshold : reference.observation.Threshold) :
    OwnedPolygonBound.cell_guard_decision owned cell threshold = PolygonBound.cell_guard_decision bound cell threshold :=
  OwnedPolygon.decision_agrees bound owned admitted
    (OwnedPolygon.capture_returned bound admitted capture afterCapture owned actual).1 cell threshold

theorem unpaid_guard_avoids_decision (owned : OwnedPolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget : CellGuardBudget)
    (empty : budget.remaining = 0#usize) :
    OwnedPolygonBound.check_cell_guard owned cell threshold budget = ok (.Err .Exhausted, budget) :=
  OwnedPolygon.check_exhausted owned cell threshold budget empty

theorem last_cell_outside_original_source (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (capture afterCapture : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound capture = ok (.Ok owned, afterCapture))
    (cell : Std.Usize) (threshold : reference.observation.Threshold) (outside : cell ≥ Slice.len bound.source) :
    OwnedPolygonBound.cell_guard_decision owned cell threshold = ok (.Err (.Cell cell (Slice.len bound.source))) := by
  rw [exact_first_unresolved_or_refusal bound admitted capture afterCapture owned actual cell threshold]
  exact PolygonCellGuard.decision_bounds_refusal bound cell threshold outside

end Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.unpaid_capture_avoids_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.unpaid_capture_avoids_geometry
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.active_source_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.active_source_roundtrip
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.original_inherited_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.original_inherited_radius
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.all_absolute_history_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.all_absolute_history_slots
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.original_rates_and_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.original_rates_and_counts
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.original_endpoints_and_durations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.original_endpoints_and_durations
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.single_capture_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.single_capture_credit
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.exact_first_unresolved_or_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.exact_first_unresolved_or_refusal
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.unpaid_guard_avoids_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.unpaid_guard_avoids_decision
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.last_cell_outside_original_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygonRegressions.last_cell_outside_original_source
