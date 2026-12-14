import Navier.Verification.OwnedAnalysis

/-! Regressions use actual emitted factory/capture returns, including exhausted capture budgets. -/

namespace Navier.Verification.OwnedAnalysisRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.GuardedInterval (stagedView)
open Navier.Verification.GuardedContinuation
open Navier.Verification.OwnedPolygonBridge
open Navier.Verification.OwnedAnalysis

set_option autoImplicit false
set_option exponentiation.threshold 16384

theorem audit_cells65_not_returned (audit : reference.transport.periodic.audit.Audit)
    (words : reference.rhs.Words) (large : audit.cells = 65#usize) :
    reference.transport.periodic.audit.Audit.words audit ≠ ok words := by
  intro actual
  obtain ⟨bounded, _⟩ := audit_words_returned audit words actual
  rw [large] at bounded
  scalar_tac

theorem successful_analysis_original_source_shape (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound)
    (actual : IntervalSource.check_owned_analysis view slabs polygon capture =
      ok (.Ok owned, afterPolygon, afterCapture)) :
    ∃ bound : PolygonBound,
      PolygonCellGuard.Admitted bound ∧ OwnedPolygon.Correspondence bound owned ∧
      bound.source.val.length = view.assessment.audit.cells.val ∧ bound.slabs = slabs ∧
      bound.inherited = view.inherited ∧ bound.rates = Array.make 2#usize
        [view.assessment.audit.right_rate, view.assessment.audit.left_rate] := by
  obtain ⟨run⟩ := check_owned_success_returned view slabs polygon afterPolygon capture afterCapture owned actual
  refine ⟨run.bound, run.bound_admitted, run.correspondence, ?_, run.bound_slabs,
    run.bound_inherited, run.bound_rates⟩
  rw [run.bound_source, run.model_source, run.input.source_length, run.input.words_length]

theorem successful_analysis_exact_capture_debit (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound)
    (actual : IntervalSource.check_owned_analysis view slabs polygon capture =
      ok (.Ok owned, afterPolygon, afterCapture)) :
    afterCapture.remaining.val + 1 = capture.remaining.val := by
  obtain ⟨run⟩ := check_owned_success_returned view slabs polygon afterPolygon capture afterCapture owned actual
  exact run.capture_debit

theorem zero_capture_budget_cannot_succeed (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound) (empty : capture.remaining = 0#usize) :
    IntervalSource.check_owned_analysis view slabs polygon capture ≠
      ok (.Ok owned, afterPolygon, afterCapture) := by
  intro actual
  have paid := successful_analysis_exact_capture_debit view slabs polygon afterPolygon capture afterCapture owned actual
  rw [empty] at paid
  scalar_tac

/-- Exhaustion precedes geometry or history copying, even for an unadmitted bound. -/
theorem capture_exhaustion_refuses_before_copy (bound : PolygonBound) (capture : PolygonCaptureBudget)
    (empty : capture.remaining = 0#usize) :
    PolygonBound.capture bound capture = ok (.Err .Exhausted, capture) := by
  rw [capture_agrees]
  exact OwnedPolygon.capture_exhausted bound capture empty

theorem factory_stage_source_radius [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (back : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    staged.source.radius = owner.radius ∧ staged.radius = staged.source.radius := by
  obtain ⟨owner_radius, source_radius⟩ := stage_source_radius owner target limit rhs afterRhs endpoint
    afterEndpoint staged back actual
  exact ⟨source_radius.symm.trans owner_radius, source_radius⟩

theorem factory_pending_source_radius [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending : PendingGuardedDelay)
    (factoryBack : PendingGuardedDelay → StagedEpisodeDelay)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (factory : PendingGuardedDelay.from_staged staged manifest request = ok (pending, factoryBack)) :
    pending.staged.source = staged.source ∧ pending.staged.radius = pending.staged.source.radius := by
  obtain ⟨returned, _, _⟩ := pending_from_staged_custody staged manifest request pending factoryBack factory
  obtain ⟨_, associated⟩ := stage_source_radius owner target limit rhs afterRhs endpoint
    afterEndpoint staged stageBack produced
  rw [returned]
  exact ⟨rfl, associated⟩

theorem refusal_keeps_saved_source (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (refusal : GuardedAnalysisRefusal) (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Err refusal, back, afterPolygon, afterCapture)) :
    refusal.pending.staged.source = pending.staged.source ∧ refusal.pending.phase = pending.phase := by
  obtain ⟨returned, _⟩ := replace_refusal_custody pending slabs polygon afterPolygon capture afterCapture refusal back actual
  rw [returned]
  exact ⟨rfl, rfl⟩

theorem capture_manifest_unchanged (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (interval : GuardedInterval)
    (actual : GuardedInterval.capture_owned staged manifest owned = ok interval) :
    interval.manifest = manifest :=
  (capture_owned_returned staged manifest owned interval actual).2.1

theorem capture_source_shape_unchanged (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (interval : GuardedInterval)
    (actual : GuardedInterval.capture_owned staged manifest owned = ok interval) :
    interval.source.origin = staged.source.origin ∧ interval.source.field = staged.source.field ∧
    interval.source.time = staged.source.time ∧ interval.source.packet = staged.source.packet ∧
    interval.source.elapsed = staged.source.elapsed ∧ interval.source.ordinal = staged.source.ordinal ∧
    interval.source.status = staged.source.status ∧ interval.source.delays = staged.source.delays ∧
    interval.source.actions = staged.source.actions ∧ interval.source.marking = staged.source.marking := by
  have source := (capture_owned_returned staged manifest owned interval actual).1
  rw [source]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem owned_capture_absolute_slab_fields (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (bound : PolygonBound) (interval : GuardedInterval)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (actual : GuardedInterval.capture_owned staged manifest owned = ok interval)
    (index : Nat) (inside : index < bound.slabs.val.length) :
    (GuardedIntervalCapture.checkedAt interval.slabs index).duration =
      (PolygonCellGuard.slabAt bound index).duration.bits ∧
    (GuardedIntervalCapture.checkedAt interval.slabs index).charge = PolygonConstruction.slot bound.charges index ∧
    (GuardedIntervalCapture.checkedAt interval.slabs index).radius = PolygonConstruction.slot bound.radii index ∧
    (GuardedIntervalCapture.checkedAt interval.slabs index).cut = PolygonConstruction.slot bound.cuts index := by
  have custody := capture_owned_same_bound staged manifest owned bound interval admitted same actual
  have slab := custody.slabs.slabs index (by omega) inside
  exact ⟨slab.duration, slab.charge, slab.radius, slab.cut⟩

theorem owned_capture_endpoint_words (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (bound : PolygonBound) (interval : GuardedInterval)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (actual : GuardedInterval.capture_owned staged manifest owned = ok interval)
    (index cell : Nat) (inside : index < bound.slabs.val.length)
    (active : cell < (PolygonCellGuard.slabAt bound index).endpoint.val.length) :
    GuardedIntervalCapture.endpointAt (GuardedIntervalCapture.checkedAt interval.slabs index).endpoint cell =
      (PolygonCellGuard.cellAt (PolygonCellGuard.slabAt bound index).endpoint cell).bits := by
  have custody := capture_owned_same_bound staged manifest owned bound interval admitted same actual
  exact (custody.slabs.slabs index (by omega) inside).endpoint.bits cell (by omega) active

theorem owned_capture_unused_slots (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (bound : PolygonBound) (interval : GuardedInterval)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (actual : GuardedInterval.capture_owned staged manifest owned = ok interval)
    (index : Nat) (inside : index < 8) (unused : bound.slabs.val.length ≤ index) :
    GuardedIntervalCapture.checkedAt interval.slabs index = GuardedIntervalCapture.zeroSlab := by
  have custody := capture_owned_same_bound staged manifest owned bound interval admitted same actual
  have untouched := custody.slabs.untouched index inside (Or.inr unused)
  have in_repeat : index < (8#usize).val := by scalar_tac
  simpa only [GuardedIntervalCapture.checkedAt, GuardedIntervalCapture.arrayAt, Array.repeat_val,
    List.getElem?_replicate, if_pos in_repeat, Option.getD_some] using untouched

/-- Totality also yields the established custody contract, without a successful-call premise. -/
theorem capture_total_with_original_bound (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (bound : PolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned) :
    ∃ interval, GuardedInterval.capture_owned staged manifest owned = ok interval ∧
      OwnedReceiptCustody staged manifest owned bound interval := by
  obtain ⟨interval, called⟩ := capture_owned_total staged manifest owned bound admitted same
  exact ⟨interval, called, capture_owned_same_bound staged manifest owned bound interval admitted same called⟩

/-- The complete source is retained after association is derived from a real successful stage. -/
theorem factory_capture_source_retained [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound) (interval : GuardedInterval)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (analysed : IntervalSource.check_owned_analysis (stagedView staged manifest) slabs polygon capture =
      ok (.Ok owned, afterPolygon, afterCapture))
    (captured : GuardedInterval.capture_owned staged manifest owned = ok interval) :
    interval.source = staged.source ∧ interval.source.radius = owner.radius ∧ interval.manifest = manifest := by
  obtain ⟨run⟩ := check_owned_success_returned (stagedView staged manifest) slabs polygon afterPolygon
    capture afterCapture owned analysed
  obtain ⟨owner_radius, associated⟩ := stage_source_radius owner target limit rhs afterRhs endpoint
    afterEndpoint staged stageBack produced
  have inherited : owned.inherited = staged.radius := run.correspondence.inherited.trans run.bound_inherited
  have custody := capture_owned_same_bound staged manifest owned run.bound interval
    run.bound_admitted run.correspondence captured
  have source : interval.source = staged.source := by rw [custody.source, inherited, associated]
  exact ⟨source, by rw [source]; exact associated.symm.trans owner_radius, custody.manifest_retained⟩

end Navier.Verification.OwnedAnalysisRegressions

/-- info: 'Navier.Verification.OwnedAnalysisRegressions.audit_cells65_not_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.audit_cells65_not_returned
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.successful_analysis_original_source_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.successful_analysis_original_source_shape
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.successful_analysis_exact_capture_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.successful_analysis_exact_capture_debit
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.zero_capture_budget_cannot_succeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.zero_capture_budget_cannot_succeed
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.capture_exhaustion_refuses_before_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.capture_exhaustion_refuses_before_copy
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.factory_stage_source_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.factory_stage_source_radius
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.factory_pending_source_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.factory_pending_source_radius
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.refusal_keeps_saved_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.refusal_keeps_saved_source
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.capture_manifest_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.capture_manifest_unchanged
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.capture_source_shape_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.capture_source_shape_unchanged
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.owned_capture_absolute_slab_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.owned_capture_absolute_slab_fields
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.owned_capture_endpoint_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.owned_capture_endpoint_words
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.owned_capture_unused_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.owned_capture_unused_slots
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.capture_total_with_original_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.capture_total_with_original_bound
/-- info: 'Navier.Verification.OwnedAnalysisRegressions.factory_capture_source_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysisRegressions.factory_capture_source_retained
