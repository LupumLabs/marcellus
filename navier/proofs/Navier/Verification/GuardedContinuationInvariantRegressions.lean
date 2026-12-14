import Navier.Verification.GuardedContinuationInvariant

/-! Regressions for inherited provenance, replenishment, paid stops and complete Ready coverage. -/

namespace Navier.Verification.GuardedContinuationInvariantRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedContinuation
open Navier.Verification.OwnedAnalysis
open Navier.Verification.OwnedManifest
open Navier.Verification.GuardedContinuationInvariant

set_option autoImplicit false

theorem replacement_retains_original_source (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending replaced : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (back : AnalysisReturned → PendingGuardedDelay) (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, back, afterPolygon, afterCapture)) :
    replaced.staged.source = staged.source ∧ replaced.manifest = manifest ∧ replaced.request = request := by
  have retained := replacement_success_invariant staged manifest request pending replaced slabs polygon
    afterPolygon capture afterCapture back valid actual
  exact ⟨congrArg (fun value : StagedEpisodeDelay => value.source) retained.staged_retained,
    retained.manifest_retained, retained.request_retained⟩

theorem replacement_discards_paid_prefix (pending replaced : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, back, afterPolygon, afterCapture)) :
    ∃ owned, replaced.phase = .Checked owned (.Unpaid 0#usize) := by
  obtain ⟨owned, _, same, _, _⟩ := replace_success_custody pending slabs polygon afterPolygon
    capture afterCapture replaced back actual
  exact ⟨owned, by rw [same]⟩

theorem refusal_keeps_prior_provenance (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay) (refusal : GuardedAnalysisRefusal)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (back : AnalysisReturned → PendingGuardedDelay) (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Err refusal, back, afterPolygon, afterCapture)) :
    Invariant staged manifest request refusal.pending ∧ refusal.pending.phase = pending.phase := by
  exact ⟨replacement_refusal_invariant staged manifest request pending refusal slabs polygon afterPolygon
    capture afterCapture back valid actual,
    congrArg PendingGuardedDelay.phase (replace_refusal_custody pending slabs polygon afterPolygon
      capture afterCapture refusal back actual).1⟩

theorem replenishment_keeps_original_candidate (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending resumed : PendingGuardedDelay) (budget afterBudget : CellGuardBudget)
    (back : GuardedDelayProgress → PendingGuardedDelay) (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
    resumed.staged.prepared.prepared.candidate = staged.prepared.prepared.candidate ∧
      Invariant staged manifest request resumed := by
  have retained := resume_pending_invariant staged manifest request pending resumed budget afterBudget back valid actual
  exact ⟨congrArg (fun value : StagedEpisodeDelay => value.prepared.prepared.candidate)
    retained.staged_retained, retained⟩

theorem past_end_cursor_excluded (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay) (owned : OwnedPolygonBound) (entry : Std.Usize)
    (valid : Invariant staged manifest request pending) (phase : pending.phase = .Checked owned (.Unpaid entry)) :
    ¬ manifest.count.val < entry.val := by
  have checked : Nonempty (SavedAnalysis staged manifest owned) ∧
      CheckpointValid manifest owned (.Unpaid entry) := by simpa only [phase] using valid.phase
  exact Nat.not_lt_of_ge checked.2.1

theorem exhausted_is_never_paid_terminal (manifest : Manifest) (owned : OwnedPolygonBound) (entry : Std.Usize) :
    ¬ CheckpointValid manifest owned (.GuardRefused entry .Exhausted) := by
  intro illegal
  exact illegal.1 rfl

theorem exhausted_entry_remains_unpaid (manifest : Manifest) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (budget : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (inside : entry.val < manifest.count.val) (empty : budget.remaining = 0#usize) :
    Manifest.check_owned_from manifest entry owned budget = ok (.Err (.Guard entry .Exhausted), budget) ∧
      stoppingCheckpoint (.Guard entry .Exhausted) = .Unpaid entry :=
  ⟨check_exhausted_entry manifest entry owned budget bounded inside empty, rfl⟩

theorem saved_inherited_radius_is_original (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (saved : SavedAnalysis staged manifest owned) :
    owned.inherited = staged.radius := saved_analysis_inherited staged manifest owned saved

theorem ready_source_and_manifest_are_original (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    prepared.interval.source = staged.source ∧ prepared.interval.manifest = manifest :=
  ⟨ready.source_retained, ready.custody.manifest_retained⟩

theorem ready_retains_every_copied_slab (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    GuardedIntervalCapture.SlabsCopied ready.saved.execution.bound 0
      (Array.repeat 8#usize GuardedIntervalCapture.zeroSlab) prepared.interval.slabs := ready.custody.slabs

theorem ready_covers_all_absolute_entries (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    ∀ entry, entry < manifest.count.val → ∀ slab, slab < ready.saved.execution.bound.slabs.val.length →
      PolygonCellGuard.cellUpper ready.saved.execution.bound (boundaryAt manifest entry).cell slab <
        PolygonCellGuard.wordValue (boundaryAt manifest entry).threshold.bits :=
  ready_every_original_guard staged manifest prepared ready

theorem paid_terminal_resume_spends_no_new_budget (pending resumed : PendingGuardedDelay)
    (owned : OwnedPolygonBound) (entry slab : Std.Usize) (budget afterBudget : CellGuardBudget)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (phase : pending.phase = .Checked owned (.Unresolved entry slab))
    (actual : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
    resumed = pending ∧ afterBudget = budget := by
  obtain ⟨same, unspent, _⟩ := resume_no_guard_work pending budget afterBudget (.Pending resumed) back
    (by simp only [phase, NoGuardWork]) actual
  exact ⟨GuardedDelayProgress.Pending.inj same, unspent⟩

theorem total_resume_returns_checked_progress (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay) (budget : CellGuardBudget)
    (valid : Invariant staged manifest request pending) :
    ∃ returned back updated, PendingGuardedDelay.resume pending budget = ok (returned, back, updated) ∧
      match returned with
      | .Pending resumed => Invariant staged manifest request resumed
      | .Ready prepared => Nonempty (ReadyEvidence staged manifest prepared) :=
  resume_total_evidence staged manifest request pending budget valid

theorem ready_rates_and_duration_are_original (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    prepared.interval.rates = Array.make 2#usize
      [staged.prepared.assessment.audit.right_rate, staged.prepared.assessment.audit.left_rate] ∧
      prepared.interval.duration = staged.prepared.assessment.duration.bits := by
  exact ⟨ready.custody.rates.trans ready.saved.execution.bound_rates, ready.custody.duration⟩

end Navier.Verification.GuardedContinuationInvariantRegressions

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.replacement_retains_original_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.replacement_retains_original_source

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.replacement_discards_paid_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.replacement_discards_paid_prefix

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.refusal_keeps_prior_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.refusal_keeps_prior_provenance

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.replenishment_keeps_original_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.replenishment_keeps_original_candidate

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.past_end_cursor_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.past_end_cursor_excluded

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.exhausted_is_never_paid_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.exhausted_is_never_paid_terminal

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.exhausted_entry_remains_unpaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.exhausted_entry_remains_unpaid

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.saved_inherited_radius_is_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.saved_inherited_radius_is_original

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.ready_source_and_manifest_are_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.ready_source_and_manifest_are_original

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.ready_retains_every_copied_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.ready_retains_every_copied_slab

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.ready_covers_all_absolute_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.ready_covers_all_absolute_entries

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.paid_terminal_resume_spends_no_new_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.paid_terminal_resume_spends_no_new_budget

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.total_resume_returns_checked_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.total_resume_returns_checked_progress

/-- info: 'Navier.Verification.GuardedContinuationInvariantRegressions.ready_rates_and_duration_are_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariantRegressions.ready_rates_and_duration_are_original
