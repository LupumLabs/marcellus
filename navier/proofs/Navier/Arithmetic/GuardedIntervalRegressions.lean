import Navier.Arithmetic.GuardedInterval

/-! Actual complete-checker refusal priority, budgets and receipt custody. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.GuardedIntervalCapture
open Navier.SourceProofs.Arithmetic.GuardedInterval
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open hybrid.reference_episode hybrid.reference_episode.guarded

namespace Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem operator_refusal_precedes_all_budgeted_work (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget : PolygonBudget) (guard_budget : CellGuardBudget) (capture : InputCapture self)
    (error : reference.transport.periodic.InputError)
    (called : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Err error)) :
    IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.Operator error), polygon_budget, guard_budget) :=
  trace_called _ _ _ _ _ _ _ (Trace.operator capture error called)

theorem polygon_exhaustion_precedes_duration_and_manifest (self : IntervalSource) (slabs : Slice PolygonSlab)
    (guard_budget : CellGuardBudget) (capture : InputCapture self) (model : reference.transport.periodic.Periodic)
    (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model)) :
    IntervalSource.check_interval self slabs ⟨0#usize⟩ guard_budget = ok (.Err (.Polygon .Exhausted), ⟨0#usize⟩, guard_budget) := by
  have polygon : Periodic.polygon model slabs self.inherited ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) :=
    PolygonConstruction.evaluate_exhausted model slabs self.inherited ⟨0#usize⟩ rfl
  exact trace_called _ _ _ _ _ _ _ (Trace.polygon capture model .Exhausted ⟨0#usize⟩ operator polygon)

theorem polygon_refusal_retains_its_debit_and_original_guard_budget (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget : CellGuardBudget) (capture : InputCapture self)
    (model : reference.transport.periodic.Periodic) (error : PolygonError)
    (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
    (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Err error, updated)) :
    IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.Polygon error), updated, guard_budget) ∧
      PolygonAccounting polygon_budget updated (.Err (.Polygon error)) := by
  have trace := Trace.polygon (guard_budget := guard_budget) capture model error updated operator polygon
  exact ⟨trace_called _ _ _ _ _ _ _ trace, trace_polygon_accounting _ _ _ _ _ _ _ trace⟩

theorem duration_history_refusal_precedes_manifest (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget : CellGuardBudget) (capture : InputCapture self)
    (model : reference.transport.periodic.Periodic) (bound : PolygonBound) (error : reference.history.HistoryError)
    (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
    (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated))
    (history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO self.assessment.duration = ok (.Err error)) :
    IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.DurationHistory error), updated, guard_budget) :=
  trace_called _ _ _ _ _ _ _ (Trace.history capture model bound updated error operator polygon history)

theorem duration_mismatch_precedes_every_manifest_entry (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget : CellGuardBudget) (capture : InputCapture self)
    (model : reference.transport.periodic.Periodic) (bound : PolygonBound) (expected elapsed : reference.history.ElapsedTime)
    (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
    (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated))
    (history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO self.assessment.duration = ok (.Ok expected))
    (elapsed_called : PolygonBound.elapsed bound = ok elapsed) (compared : same_elapsed elapsed expected = ok false) :
    IntervalSource.check_interval self slabs polygon_budget guard_budget =
      ok (.Err (.DurationMismatch self.assessment.duration.bits), updated, guard_budget) :=
  trace_called _ _ _ _ _ _ _ (Trace.mismatch capture model bound updated expected elapsed operator polygon history elapsed_called compared)

theorem every_early_refusal_preserves_guard_allowance (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (returned : Returned)
    (admitted : Admitted self slabs) (before : BeforeManifest returned)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (returned, updated, final)) :
    final = guard_budget := (actual_budget_accounting _ _ _ _ _ _ _ admitted called).2 before

theorem successful_duration_is_exact_sum_of_original_slab_words (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Ok interval, updated, final)) :
    ∃ (model : reference.transport.periodic.Periodic),
      PolygonConstruction.timePrefix (PolygonConstructionAdmission.originalInput model slabs self.inherited) slabs.val.length =
        Word.magnitude self.assessment.duration.bits ∧ interval.duration = self.assessment.duration.bits := by
  obtain ⟨capture, model, bound, expected, elapsed, meaning⟩ := successful_receipt_semantics _ _ _ _ _ _ _ admitted called
  exact ⟨model, meaning.total_duration, meaning.receipt.duration⟩

theorem least_subnormal_duration_mismatch_is_not_rounded_away (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (admitted : Admitted self slabs) (subnormal : self.assessment.duration.bits = 1#u64)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.DurationMismatch 1#u64), updated, final)) :
    final = guard_budget ∧ ∃ (model : reference.transport.periodic.Periodic),
      PolygonConstruction.timePrefix (PolygonConstructionAdmission.originalInput model slabs self.inherited) slabs.val.length ≠ 1 := by
  obtain ⟨bits, retained, capture, model, bound, operator, polygon, construction, different⟩ :=
    actual_duration_mismatch _ _ _ _ _ _ _ admitted called
  refine ⟨retained, model, ?_⟩
  simpa only [subnormal, show Word.magnitude 1#u64 = 1 from by decide] using different

theorem success_spends_one_polygon_debit_and_all_original_manifest_entries (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Ok interval, updated, final)) :
    PolygonConstructionAdmission.Paid polygon_budget updated ∧ final.remaining.val + self.manifest.count.val = guard_budget.remaining.val := by
  obtain ⟨capture, model, bound, expected, elapsed, meaning⟩ := successful_receipt_semantics _ _ _ _ _ _ _ admitted called
  exact ⟨meaning.paid, meaning.guard_debit⟩

theorem success_checks_every_original_entry_against_same_constructed_bound (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Ok interval, updated, final)) :
    ∃ (model : reference.transport.periodic.Periodic) (bound : PolygonBound),
      Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated) ∧
      Manifest.check_bound self.manifest bound guard_budget = ok (.Ok (), final) ∧
      ∀ index, index < self.manifest.count.val → ∀ slab, slab < bound.slabs.val.length →
        PolygonCellGuard.cellUpper bound (ManifestGuard.boundaryAt self.manifest index).cell slab <
          PolygonCellGuard.wordValue (ManifestGuard.boundaryAt self.manifest index).threshold.bits := by
  obtain ⟨capture, model, bound, expected, elapsed, meaning⟩ := successful_receipt_semantics _ _ _ _ _ _ _ admitted called
  exact ⟨model, bound, meaning.polygon, meaning.manifest, meaning.original_entries⟩

theorem last_entry_sixty_three_paid_refusal_retains_sixty_four_debits (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (error : CellGuardError)
    (admitted : Admitted self slabs) (paid : error ≠ .Exhausted)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.Guard 63#usize error), updated, final)) :
    self.manifest.count.val = 64 ∧ final.remaining.val + 64 = guard_budget.remaining.val := by
  obtain ⟨capture, model, bound, operator, polygon, manifest, stop⟩ := actual_first_guard_refusal _ _ _ _ _ _ _ _ admitted called
  have original := stop.original
  have bounded := admitted.manifest.bounded
  refine ⟨by scalar_tac, ?_⟩
  obtain ⟨before, debit, actual, exhausted | retained⟩ := stop.failed
  · exact False.elim (paid exhausted.2.1)
  · have charged := retained.2.1
    scalar_tac

theorem first_unresolved_entry_keeps_its_own_earliest_slab (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (entry slab : Std.Usize)
    (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.Unresolved entry slab), updated, final)) :
    ∃ (bound : PolygonBound), ManifestGuard.UnresolvedStop self.manifest bound 0#usize guard_budget final entry slab := by
  obtain ⟨capture, model, bound, operator, polygon, manifest, stop⟩ := actual_first_unresolved_entry_and_slab _ _ _ _ _ _ _ _ admitted called
  exact ⟨bound, stop⟩

theorem receipt_keeps_original_snapshot_instead_of_prospective_value (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (prospective : EpisodeSnapshot)
    (admitted : Admitted self slabs) (different : self.snapshot ≠ prospective)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Ok interval, updated, final)) :
    interval.source = self.snapshot ∧ interval.source ≠ prospective := by
  obtain ⟨capture, model, bound, expected, elapsed, meaning⟩ := successful_receipt_semantics _ _ _ _ _ _ _ admitted called
  exact ⟨meaning.receipt.source, by simpa only [meaning.receipt.source] using different⟩

theorem successful_receipt_keeps_absolute_slots_and_zero_padding (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Ok interval, updated, final)) :
    ∃ (bound : PolygonBound), ReceiptCustody self slabs bound interval := by
  obtain ⟨capture, model, bound, expected, elapsed, meaning⟩ := successful_receipt_semantics _ _ _ _ _ _ _ admitted called
  exact ⟨bound, meaning.receipt⟩

theorem altered_analysis_endpoint_is_captured_without_replacing_candidate (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (slab cell : Nat) (admitted : Admitted self slabs)
    (inside : slab < slabs.val.length) (in_endpoint : cell < (analysisAt slabs slab).endpoint.val.length)
    (different : (PolygonCellGuard.cellAt (analysisAt slabs slab).endpoint cell).bits ≠ arrayAt self.assessment.candidate 0#u64 cell)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Ok interval, updated, final)) :
    endpointAt (checkedAt interval.slabs slab).endpoint cell = (PolygonCellGuard.cellAt (analysisAt slabs slab).endpoint cell).bits ∧
      endpointAt (checkedAt interval.slabs slab).endpoint cell ≠ arrayAt self.assessment.candidate 0#u64 cell ∧
      interval.source = self.snapshot := by
  obtain ⟨capture, model, bound, expected, elapsed, meaning⟩ := successful_receipt_semantics _ _ _ _ _ _ _ admitted called
  have slab_same : PolygonCellGuard.slabAt bound slab = analysisAt slabs slab := by
    simp only [PolygonCellGuard.slabAt, analysisAt, PolygonConstructionAdmission.slabAt,
      meaning.bound_slabs, List.getElem?_eq_getElem inside, Option.getD_some]
  have row := meaning.receipt.slabs.slabs slab (by scalar_tac) (by rw [meaning.bound_slabs]; exact inside)
  have copied := row.endpoint.bits cell (Nat.zero_le _) (by rw [slab_same]; exact in_endpoint)
  rw [slab_same] at copied
  exact ⟨copied, by simpa only [copied] using different, meaning.receipt.source⟩

theorem last_entry_sixty_three_exhaustion_precedes_its_decision (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.Guard 63#usize .Exhausted), updated, final)) :
    self.manifest.count.val = 64 ∧ guard_budget.remaining.val = 63 ∧ final.remaining = 0#usize := by
  obtain ⟨capture, model, bound, operator, polygon, manifest, stop⟩ := actual_first_guard_refusal _ _ _ _ _ _ _ _ admitted called
  have valid := PeriodicAdmission.new_spec capture.source capture.right capture.left capture.source_valid capture.right_valid capture.left_valid
  simp only [operator, spec_ok] at valid
  have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs self.inherited polygon_budget updated bound valid.2.2.2.maximum polygon
  obtain ⟨original, empty, spent, earlier⟩ := ManifestGuard.exhaustion_exact_debit self.manifest bound guard_budget final 63#usize admitted.manifest.bounded bound_admitted manifest
  exact ⟨by have bounded := admitted.manifest.bounded; scalar_tac, by scalar_tac, empty⟩

theorem owning_constructor_forwards_early_refusal_and_budgets (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget : CellGuardBudget) (error : GuardedDelayError)
    (called : IntervalSource.check_interval (stagedView staged manifest) slabs polygon_budget guard_budget = ok (.Err error, updated, guard_budget)) :
    ∃ back, PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Err error, back, updated, guard_budget) ∧
      ∀ argument, back argument = staged := by
  obtain ⟨back, actual, transport, restored⟩ := check_staged_follows_interval staged manifest slabs polygon_budget updated guard_budget guard_budget (.Err error) called
  exact ⟨back, actual, transport⟩

theorem owning_constructor_keeps_retained_candidate_and_original_source (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (prepared : PreparedGuardedDelay) (back : StagedReturned → StagedEpisodeDelay)
    (admitted : Admitted (stagedView staged manifest) slabs)
    (called : PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Ok prepared, back, updated, final)) :
    prepared.staged.prepared.prepared.candidate = staged.prepared.prepared.candidate ∧
      prepared.staged.prepared.prepared.acceptance = staged.prepared.prepared.acceptance ∧
      prepared.staged.prepared.assessment = staged.prepared.assessment ∧
      prepared.staged.source = staged.source ∧ prepared.interval.source = staged.source := by
  obtain ⟨same, restored, capture, model, bound, expected, elapsed, meaning⟩ := successful_staged_constructor staged manifest slabs polygon_budget updated guard_budget final prepared back admitted called
  exact ⟨by rw [same], by rw [same], by rw [same], by rw [same], meaning.receipt.source⟩

theorem owning_continuation_changes_only_borrowed_fields (staged supplied : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (prepared : PreparedGuardedDelay) (back : StagedReturned → StagedEpisodeDelay)
    (checked : hybrid.reference_episode.guarded.GuardedInterval)
    (admitted : Admitted (stagedView staged manifest) slabs)
    (called : PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Ok prepared, back, updated, final)) :
    (back (.Ok ⟨supplied, checked⟩)).prepared.prepared.state = supplied.prepared.prepared.state ∧
      (back (.Ok ⟨supplied, checked⟩)).prepared.prepared.remaining = supplied.prepared.prepared.remaining ∧
      (back (.Ok ⟨supplied, checked⟩)).prepared.prepared.candidate = staged.prepared.prepared.candidate ∧
      (back (.Ok ⟨supplied, checked⟩)).prepared.prepared.acceptance = staged.prepared.prepared.acceptance ∧
      (back (.Ok ⟨supplied, checked⟩)).prepared.assessment = staged.prepared.assessment ∧
      (back (.Ok ⟨supplied, checked⟩)).next = staged.next ∧
      (back (.Ok ⟨supplied, checked⟩)).source = staged.source ∧
      (back (.Ok ⟨supplied, checked⟩)).snapshot = staged.snapshot := by
  have transport := successful_staged_backward_transport staged manifest slabs polygon_budget updated guard_budget final prepared back admitted called
  rw [transport]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem commit_zero_allowance_has_emitted_arithmetic_failure (prepared : PreparedGuardedDelay)
    (empty : prepared.staged.prepared.prepared.remaining = 0#u64) :
    PreparedGuardedDelay.commit prepared = fail .integerOverflow := by
  have classified := guarded_commit_classification prepared
  simpa only [if_pos empty] using classified

theorem commit_one_allowance_reaches_zero (prepared : PreparedGuardedDelay)
    (single : prepared.staged.prepared.prepared.remaining = 1#u64) :
    PreparedGuardedDelay.commit prepared = ok (committedReceipt prepared, committedPrepared prepared 0#u64) := by
  obtain ⟨remaining, called, debit⟩ := guarded_commit_spec prepared (by rw [single]; scalar_tac)
  have zero : remaining = 0#u64 := by rw [single] at debit; scalar_tac
  simpa only [zero] using called

theorem commit_two_allowances_spends_exactly_one (prepared : PreparedGuardedDelay)
    (two : prepared.staged.prepared.prepared.remaining = 2#u64) :
    PreparedGuardedDelay.commit prepared = ok (committedReceipt prepared, committedPrepared prepared 1#u64) := by
  obtain ⟨remaining, called, debit⟩ := guarded_commit_spec prepared (by rw [two]; scalar_tac)
  have one : remaining = 1#u64 := by rw [two] at debit; scalar_tac
  simpa only [one] using called

theorem commit_installs_retained_candidate_and_keeps_analysis_assessment (prepared updated : PreparedGuardedDelay) (delay : GuardedEpisodeDelay)
    (positive : 0 < prepared.staged.prepared.prepared.remaining.val)
    (called : PreparedGuardedDelay.commit prepared = ok (delay, updated)) :
    updated.staged.prepared.prepared.state = prepared.staged.prepared.prepared.candidate ∧
      updated.staged.prepared.prepared.candidate = prepared.staged.prepared.prepared.candidate ∧
      updated.staged.prepared.assessment = prepared.staged.prepared.assessment ∧
      delay.delay.retired = prepared.staged.prepared.prepared.state ∧
      delay.delay.receipt = prepared.staged.prepared.prepared.acceptance ∧
      delay.interval = prepared.interval := by
  obtain ⟨remaining, rfl, rfl, paid⟩ := actual_commit_custody prepared updated delay positive called
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem commit_copies_precomputed_ledger_without_new_numerical_work (prepared updated : PreparedGuardedDelay) (delay : GuardedEpisodeDelay)
    (positive : 0 < prepared.staged.prepared.prepared.remaining.val)
    (called : PreparedGuardedDelay.commit prepared = ok (delay, updated)) :
    updated.staged.radius = prepared.staged.next.radius ∧
      updated.staged.elapsed = prepared.staged.next.elapsed ∧
      updated.staged.ordinal = prepared.staged.next.ordinal ∧
      updated.staged.packet = prepared.staged.next.packet ∧
      updated.staged.next = prepared.staged.next ∧
      updated.staged.source = prepared.staged.source ∧
      updated.staged.snapshot = prepared.staged.snapshot := by
  obtain ⟨remaining, rfl, rfl, paid⟩ := actual_commit_custody prepared updated delay positive called
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem checked_commit_distinguishes_original_and_prospective_snapshots (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (prepared installed : PreparedGuardedDelay) (back : StagedReturned → StagedEpisodeDelay) (delay : GuardedEpisodeDelay)
    (admitted : Admitted (stagedView staged manifest) slabs)
    (positive : 0 < staged.prepared.prepared.remaining.val)
    (checked : PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Ok prepared, back, updated, final))
    (committed : PreparedGuardedDelay.commit prepared = ok (delay, installed)) :
    delay.interval.source = staged.source ∧ delay.delay.snapshot = staged.snapshot ∧
      installed.staged.prepared.prepared.state = staged.prepared.prepared.candidate := by
  obtain ⟨same, restored, capture, model, bound, expected, elapsed, meaning⟩ := successful_staged_constructor staged manifest slabs polygon_budget updated guard_budget final prepared back admitted checked
  obtain ⟨remaining, delay_same, installed_same, debit⟩ := actual_commit_custody prepared installed delay (by simpa only [same] using positive) committed
  rw [delay_same, installed_same]
  exact ⟨meaning.receipt.source, by change prepared.staged.snapshot = staged.snapshot; rw [same], by change prepared.staged.prepared.prepared.candidate = staged.prepared.prepared.candidate; rw [same]⟩

theorem checked_commit_returns_installed_borrowed_fields_through_original_loan (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (prepared installed : PreparedGuardedDelay) (back : StagedReturned → StagedEpisodeDelay) (delay : GuardedEpisodeDelay)
    (admitted : Admitted (stagedView staged manifest) slabs)
    (positive : 0 < staged.prepared.prepared.remaining.val)
    (checked : PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Ok prepared, back, updated, final))
    (committed : PreparedGuardedDelay.commit prepared = ok (delay, installed)) :
    ∃ remaining, remaining.val + 1 = staged.prepared.prepared.remaining.val ∧
      back (.Ok installed) = committedStaged staged remaining := by
  obtain ⟨remaining, actual, same, debit, transport, meaning⟩ := checked_commit_preserves_certified_interval staged manifest slabs polygon_budget updated guard_budget final prepared back admitted positive checked
  have identical : committedReceipt prepared = delay ∧ committedPrepared prepared remaining = installed := by
    simpa only [Result.ok.injEq, Prod.mk.injEq] using actual.symm.trans committed
  exact ⟨remaining, debit, by rw [← identical.2]; exact transport⟩

end Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.operator_refusal_precedes_all_budgeted_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.operator_refusal_precedes_all_budgeted_work

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.polygon_exhaustion_precedes_duration_and_manifest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.polygon_exhaustion_precedes_duration_and_manifest

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.polygon_refusal_retains_its_debit_and_original_guard_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.polygon_refusal_retains_its_debit_and_original_guard_budget

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.duration_history_refusal_precedes_manifest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.duration_history_refusal_precedes_manifest

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.duration_mismatch_precedes_every_manifest_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.duration_mismatch_precedes_every_manifest_entry

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.every_early_refusal_preserves_guard_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.every_early_refusal_preserves_guard_allowance

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.successful_duration_is_exact_sum_of_original_slab_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.successful_duration_is_exact_sum_of_original_slab_words

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.least_subnormal_duration_mismatch_is_not_rounded_away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.least_subnormal_duration_mismatch_is_not_rounded_away

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.success_spends_one_polygon_debit_and_all_original_manifest_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.success_spends_one_polygon_debit_and_all_original_manifest_entries

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.success_checks_every_original_entry_against_same_constructed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.success_checks_every_original_entry_against_same_constructed_bound

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.last_entry_sixty_three_paid_refusal_retains_sixty_four_debits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.last_entry_sixty_three_paid_refusal_retains_sixty_four_debits

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.first_unresolved_entry_keeps_its_own_earliest_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.first_unresolved_entry_keeps_its_own_earliest_slab

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.receipt_keeps_original_snapshot_instead_of_prospective_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.receipt_keeps_original_snapshot_instead_of_prospective_value

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.successful_receipt_keeps_absolute_slots_and_zero_padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.successful_receipt_keeps_absolute_slots_and_zero_padding

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.altered_analysis_endpoint_is_captured_without_replacing_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.altered_analysis_endpoint_is_captured_without_replacing_candidate

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.last_entry_sixty_three_exhaustion_precedes_its_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.last_entry_sixty_three_exhaustion_precedes_its_decision

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.owning_constructor_forwards_early_refusal_and_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.owning_constructor_forwards_early_refusal_and_budgets

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.owning_constructor_keeps_retained_candidate_and_original_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.owning_constructor_keeps_retained_candidate_and_original_source

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.owning_continuation_changes_only_borrowed_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.owning_continuation_changes_only_borrowed_fields

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_zero_allowance_has_emitted_arithmetic_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_zero_allowance_has_emitted_arithmetic_failure

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_one_allowance_reaches_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_one_allowance_reaches_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_two_allowances_spends_exactly_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_two_allowances_spends_exactly_one

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_installs_retained_candidate_and_keeps_analysis_assessment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_installs_retained_candidate_and_keeps_analysis_assessment

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_copies_precomputed_ledger_without_new_numerical_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.commit_copies_precomputed_ledger_without_new_numerical_work

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.checked_commit_distinguishes_original_and_prospective_snapshots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.checked_commit_distinguishes_original_and_prospective_snapshots

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.checked_commit_returns_installed_borrowed_fields_through_original_loan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalRegressions.checked_commit_returns_installed_borrowed_fields_through_original_loan
