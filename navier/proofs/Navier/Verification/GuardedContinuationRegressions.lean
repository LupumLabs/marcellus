import Navier.Verification.GuardedContinuation

/-! Regressions for phase work, complete refusal custody, cursor reset and six-loan transport. -/

namespace Navier.Verification.GuardedContinuationRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.GuardedContinuation

set_option autoImplicit false

theorem needs_analysis_no_work (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (returned : GuardedDelayProgress)
    (back : GuardedDelayProgress → PendingGuardedDelay) (phase : pending.phase = .NeedsAnalysis)
    (actual : PendingGuardedDelay.resume pending budget = ok (returned, back, afterBudget)) :
    returned = .Pending pending ∧ afterBudget = budget := by
  obtain ⟨same, unspent, _⟩ := resume_no_guard_work pending budget afterBudget returned back
    (by simp only [phase, NoGuardWork]) actual
  exact ⟨same, unspent⟩

theorem paid_unresolved_no_work (pending : PendingGuardedDelay) (analysis : OwnedPolygonBound)
    (entry slab : Std.Usize) (budget afterBudget : CellGuardBudget) (returned : GuardedDelayProgress)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (phase : pending.phase = .Checked analysis (.Unresolved entry slab))
    (actual : PendingGuardedDelay.resume pending budget = ok (returned, back, afterBudget)) :
    returned = .Pending pending ∧ afterBudget = budget := by
  obtain ⟨same, unspent, _⟩ := resume_no_guard_work pending budget afterBudget returned back
    (by simp only [phase, NoGuardWork]) actual
  exact ⟨same, unspent⟩

theorem paid_refusal_no_work (pending : PendingGuardedDelay) (analysis : OwnedPolygonBound)
    (entry : Std.Usize) (error : CellGuardError) (budget afterBudget : CellGuardBudget)
    (returned : GuardedDelayProgress) (back : GuardedDelayProgress → PendingGuardedDelay)
    (phase : pending.phase = .Checked analysis (.GuardRefused entry error))
    (actual : PendingGuardedDelay.resume pending budget = ok (returned, back, afterBudget)) :
    returned = .Pending pending ∧ afterBudget = budget := by
  obtain ⟨same, unspent, _⟩ := resume_no_guard_work pending budget afterBudget returned back
    (by simp only [phase, NoGuardWork]) actual
  exact ⟨same, unspent⟩

/-- A reached refusal may spend work, but cannot replace the old analysis or cursor. -/
theorem refusal_analysis_cursor_unchanged (pending : PendingGuardedDelay)
    (analysis : OwnedPolygonBound) (checkpoint : ManifestCheckpoint) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (refusal : GuardedAnalysisRefusal) (back : AnalysisReturned → PendingGuardedDelay)
    (phase : pending.phase = .Checked analysis checkpoint)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Err refusal, back, afterPolygon, afterCapture)) :
    refusal.pending = pending ∧ refusal.pending.phase = .Checked analysis checkpoint ∧
    IntervalSource.check_owned_analysis
      (Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView pending.staged pending.manifest)
      slabs polygon capture = ok (.Err refusal.error, afterPolygon, afterCapture) := by
  obtain ⟨same, _, _, called⟩ :=
    replace_refusal_custody pending slabs polygon afterPolygon capture afterCapture refusal back actual
  exact ⟨same, by rw [same]; exact phase, called⟩

/-- Any successful new analysis starts at zero even when the original analysis had paid work. -/
theorem replacement_resets_cursor_zero (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (replaced : PendingGuardedDelay) (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, back, afterPolygon, afterCapture)) :
    replaced.staged = pending.staged ∧ replaced.manifest = pending.manifest ∧
    replaced.request = pending.request ∧ ∃ analysis, replaced.phase = .Checked analysis (.Unpaid 0#usize) := by
  obtain ⟨analysis, _, same, _⟩ :=
    replace_success_custody pending slabs polygon afterPolygon capture afterCapture replaced back actual
  rw [same]
  exact ⟨rfl, rfl, rfl, analysis, rfl⟩

theorem replacement_six_loan_transport (pending supplied : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (replaced : PendingGuardedDelay) (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, back, afterPolygon, afterCapture)) :
    (back (.Ok supplied)).staged.prepared.prepared.state = supplied.staged.prepared.prepared.state ∧
    (back (.Ok supplied)).staged.prepared.prepared.remaining = supplied.staged.prepared.prepared.remaining ∧
    (back (.Ok supplied)).staged.radius = supplied.staged.radius ∧
    (back (.Ok supplied)).staged.elapsed = supplied.staged.elapsed ∧
    (back (.Ok supplied)).staged.ordinal = supplied.staged.ordinal ∧
    (back (.Ok supplied)).staged.packet = supplied.staged.packet := by
  obtain ⟨_, _, _, backward, _⟩ :=
    replace_success_custody pending slabs polygon afterPolygon capture afterCapture replaced back actual
  rw [backward]
  exact restorePending_six_loans pending supplied.staged

theorem refusal_six_loan_transport (pending : PendingGuardedDelay) (supplied : GuardedAnalysisRefusal)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget) (refusal : GuardedAnalysisRefusal)
    (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Err refusal, back, afterPolygon, afterCapture)) :
    back (.Err supplied) = restorePending pending supplied.pending.staged ∧
    (back (.Err supplied)).phase = pending.phase ∧
    (back (.Err supplied)).manifest = pending.manifest ∧
    (back (.Err supplied)).request = pending.request := by
  obtain ⟨_, _, backward, _⟩ :=
    replace_refusal_custody pending slabs polygon afterPolygon capture afterCapture refusal back actual
  rw [backward]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem resume_ready_six_loan_transport (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (prepared supplied : PreparedGuardedDelay)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, afterBudget)) :
    (back (.Ready supplied)).staged.prepared.prepared.state = supplied.staged.prepared.prepared.state ∧
    (back (.Ready supplied)).staged.prepared.prepared.remaining = supplied.staged.prepared.prepared.remaining ∧
    (back (.Ready supplied)).staged.radius = supplied.staged.radius ∧
    (back (.Ready supplied)).staged.elapsed = supplied.staged.elapsed ∧
    (back (.Ready supplied)).staged.ordinal = supplied.staged.ordinal ∧
    (back (.Ready supplied)).staged.packet = supplied.staged.packet := by
  obtain ⟨custody, _⟩ := resume_returned_custody pending budget afterBudget (.Ready prepared) back actual
  rw [custody.backward]
  exact restorePending_six_loans pending supplied.staged

theorem resume_pending_six_loan_transport (pending resumed supplied : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
    (back (.Pending supplied)).staged.prepared.prepared.state = supplied.staged.prepared.prepared.state ∧
    (back (.Pending supplied)).staged.prepared.prepared.remaining = supplied.staged.prepared.prepared.remaining ∧
    (back (.Pending supplied)).staged.radius = supplied.staged.radius ∧
    (back (.Pending supplied)).staged.elapsed = supplied.staged.elapsed ∧
    (back (.Pending supplied)).staged.ordinal = supplied.staged.ordinal ∧
    (back (.Pending supplied)).staged.packet = supplied.staged.packet := by
  obtain ⟨custody, _⟩ := resume_returned_custody pending budget afterBudget (.Pending resumed) back actual
  rw [custody.backward]
  exact restorePending_six_loans pending supplied.staged

/-- Changing supplied evidence, policy/request and phase cannot alter any returned loan. -/
theorem replacement_immutable_evidence (pending supplied evidence : PendingGuardedDelay)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget) (replaced : PendingGuardedDelay)
    (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, back, afterPolygon, afterCapture)) :
    back (.Ok { supplied with
      staged := { supplied.staged with
        prepared := { supplied.staged.prepared with
          prepared := { supplied.staged.prepared.prepared with
            candidate := evidence.staged.prepared.prepared.candidate,
            acceptance := evidence.staged.prepared.prepared.acceptance },
          assessment := evidence.staged.prepared.assessment },
        next := evidence.staged.next, source := evidence.staged.source, snapshot := evidence.staged.snapshot },
      manifest := evidence.manifest, request := evidence.request, phase := evidence.phase }) =
    back (.Ok supplied) := by
  obtain ⟨_, _, _, backward, _⟩ :=
    replace_success_custody pending slabs polygon afterPolygon capture afterCapture replaced back actual
  rw [backward]
  rfl

theorem resume_ready_immutable_evidence (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (prepared supplied evidence : PreparedGuardedDelay)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, afterBudget)) :
    back (.Ready { supplied with
      staged := { supplied.staged with
        prepared := { supplied.staged.prepared with
          prepared := { supplied.staged.prepared.prepared with
            candidate := evidence.staged.prepared.prepared.candidate,
            acceptance := evidence.staged.prepared.prepared.acceptance },
          assessment := evidence.staged.prepared.assessment },
        next := evidence.staged.next, source := evidence.staged.source, snapshot := evidence.staged.snapshot },
      interval := evidence.interval }) = back (.Ready supplied) := by
  obtain ⟨custody, _⟩ := resume_returned_custody pending budget afterBudget (.Ready prepared) back actual
  rw [custody.backward]
  rfl

theorem resume_pending_immutable_evidence (pending resumed supplied evidence : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
    back (.Pending { supplied with
      staged := { supplied.staged with
        prepared := { supplied.staged.prepared with
          prepared := { supplied.staged.prepared.prepared with
            candidate := evidence.staged.prepared.prepared.candidate,
            acceptance := evidence.staged.prepared.prepared.acceptance },
          assessment := evidence.staged.prepared.assessment },
        next := evidence.staged.next, source := evidence.staged.source, snapshot := evidence.staged.snapshot },
      manifest := evidence.manifest, request := evidence.request, phase := evidence.phase }) =
    back (.Pending supplied) := by
  obtain ⟨custody, _⟩ := resume_returned_custody pending budget afterBudget (.Pending resumed) back actual
  rw [custody.backward]
  rfl

theorem ready_preserves_candidate_source (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (prepared : PreparedGuardedDelay)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, afterBudget)) :
    prepared.staged.prepared.prepared.candidate = pending.staged.prepared.prepared.candidate ∧
    prepared.staged.source = pending.staged.source := by
  obtain ⟨same, _⟩ := resume_ready_custody pending budget afterBudget prepared back actual
  rw [same]
  exact ⟨rfl, rfl⟩

/-- An exhausted helper return saves that stopping entry as unpaid and keeps the old analysis. -/
theorem exhausted_stopping_entry_remains_unpaid (pending resumed : PendingGuardedDelay)
    (analysis : OwnedPolygonBound) (entry stopped : Std.Usize) (budget afterBudget : CellGuardBudget)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (phase : pending.phase = .Checked analysis (.Unpaid entry))
    (reached : Manifest.check_owned_from pending.manifest entry analysis budget =
      ok (.Err (.Guard stopped .Exhausted), afterBudget))
    (actual : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
    resumed.phase = .Checked analysis (.Unpaid stopped) := by
  obtain ⟨error, called, same⟩ :=
    resume_unpaid_pending_custody pending resumed analysis entry budget afterBudget back phase actual
  have error_same : error = .Guard stopped .Exhausted := by
    simpa only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq, and_true]
      using called.symm.trans reached
  rw [error_same] at same
  rw [same]
  rfl

theorem replacement_wrong_variant_retains_original (pending : PendingGuardedDelay)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget) (returned : AnalysisReturned)
    (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (returned, back, afterPolygon, afterCapture)) :
    match returned with
    | .Ok _ => ∀ refusal, back (.Err refusal) = pending
    | .Err _ => ∀ supplied, back (.Ok supplied) = pending := by
  obtain ⟨_, _, _, backward⟩ :=
    replace_analysis_returned pending slabs polygon afterPolygon capture afterCapture returned back actual
  cases returned <;> intro supplied <;> rw [backward] <;> rfl

theorem resume_wrong_variant_retains_original (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (returned : GuardedDelayProgress)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (returned, back, afterBudget)) :
    match returned with
    | .Ready _ => ∀ supplied, back (.Pending supplied) = pending
    | .Pending _ => ∀ supplied, back (.Ready supplied) = pending := by
  obtain ⟨custody, _⟩ := resume_returned_custody pending budget afterBudget returned back actual
  cases returned <;> intro supplied <;> rw [custody.backward] <;> rfl

end Navier.Verification.GuardedContinuationRegressions

/-- info: 'Navier.Verification.GuardedContinuationRegressions.needs_analysis_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.needs_analysis_no_work
/-- info: 'Navier.Verification.GuardedContinuationRegressions.paid_unresolved_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.paid_unresolved_no_work
/-- info: 'Navier.Verification.GuardedContinuationRegressions.paid_refusal_no_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.paid_refusal_no_work
/-- info: 'Navier.Verification.GuardedContinuationRegressions.refusal_analysis_cursor_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.refusal_analysis_cursor_unchanged
/-- info: 'Navier.Verification.GuardedContinuationRegressions.replacement_resets_cursor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.replacement_resets_cursor_zero
/-- info: 'Navier.Verification.GuardedContinuationRegressions.replacement_six_loan_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.replacement_six_loan_transport
/-- info: 'Navier.Verification.GuardedContinuationRegressions.refusal_six_loan_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.refusal_six_loan_transport
/-- info: 'Navier.Verification.GuardedContinuationRegressions.resume_ready_six_loan_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.resume_ready_six_loan_transport
/-- info: 'Navier.Verification.GuardedContinuationRegressions.resume_pending_six_loan_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.resume_pending_six_loan_transport
/-- info: 'Navier.Verification.GuardedContinuationRegressions.replacement_immutable_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.replacement_immutable_evidence
/-- info: 'Navier.Verification.GuardedContinuationRegressions.resume_ready_immutable_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.resume_ready_immutable_evidence
/-- info: 'Navier.Verification.GuardedContinuationRegressions.resume_pending_immutable_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.resume_pending_immutable_evidence
/-- info: 'Navier.Verification.GuardedContinuationRegressions.ready_preserves_candidate_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.ready_preserves_candidate_source
/-- info: 'Navier.Verification.GuardedContinuationRegressions.exhausted_stopping_entry_remains_unpaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.exhausted_stopping_entry_remains_unpaid
/-- info: 'Navier.Verification.GuardedContinuationRegressions.replacement_wrong_variant_retains_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.replacement_wrong_variant_retains_original
/-- info: 'Navier.Verification.GuardedContinuationRegressions.resume_wrong_variant_retains_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationRegressions.resume_wrong_variant_retains_original
