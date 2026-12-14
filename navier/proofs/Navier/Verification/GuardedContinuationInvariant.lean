import Navier.Verification.OwnedAnalysis
import Navier.Verification.OwnedManifest

/-! Factory provenance, paid prefixes and Ready evidence for the actual continuation.
The invariant is conditional on an actual staged source and admitted manifest.
It is preserved by emitted replacement and resume calls, without granting
authority to fabricated erased checkpoints or arbitrary backward payloads.
-/

namespace Navier.Verification.GuardedContinuationInvariant

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.GuardedInterval (stagedView)
open Navier.Verification.GuardedContinuation
open Navier.Verification.OwnedAnalysis
open Navier.Verification.OwnedManifest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The saved analysis is the result of this source's actual successful checker. -/
structure SavedAnalysis (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) where
  slabs : Slice PolygonSlab
  polygon : PolygonBudget
  afterPolygon : PolygonBudget
  capture : PolygonCaptureBudget
  afterCapture : PolygonCaptureBudget
  called : IntervalSource.check_owned_analysis (stagedView staged manifest) slabs polygon capture =
    ok (.Ok owned, afterPolygon, afterCapture)
  execution : AnalysisExecution (stagedView staged manifest) slabs polygon afterPolygon capture afterCapture owned

theorem saved_analysis_returned (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget)
    (called : IntervalSource.check_owned_analysis (stagedView staged manifest) slabs polygon capture =
      ok (.Ok owned, afterPolygon, afterCapture)) : Nonempty (SavedAnalysis staged manifest owned) := by
  obtain ⟨run⟩ := check_owned_success_returned _ _ _ _ _ _ _ called
  exact ⟨⟨slabs, polygon, afterPolygon, capture, afterCapture, called, run⟩⟩

theorem saved_analysis_inherited (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (saved : SavedAnalysis staged manifest owned) :
    owned.inherited = staged.radius :=
  saved.execution.correspondence.inherited.trans saved.execution.bound_inherited

/-- Paid terminal checkpoints retain the actual stopping call; unpaid entry zero needs none. -/
def CheckpointValid (manifest : Manifest) (owned : OwnedPolygonBound) : ManifestCheckpoint → Prop
  | .Unpaid entry => entry.val ≤ manifest.count.val ∧ Covered manifest owned 0 entry.val
  | .Unresolved entry slab => entry.val < manifest.count.val ∧ Covered manifest owned 0 entry.val ∧
      ∃ start budget updated, Manifest.check_owned_from manifest start owned budget =
        ok (.Err (.Unresolved entry slab), updated)
  | .GuardRefused entry error => error ≠ .Exhausted ∧ entry.val < manifest.count.val ∧
      Covered manifest owned 0 entry.val ∧
      ∃ start budget updated, Manifest.check_owned_from manifest start owned budget =
        ok (.Err (.Guard entry error), updated)

/-- Immutable context and analysis provenance survive every returned Pending. -/
structure Invariant (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (pending : PendingGuardedDelay) : Prop where
  staged_retained : pending.staged = staged
  manifest_retained : pending.manifest = manifest
  request_retained : pending.request = request
  bounded : manifest.count.val ≤ 64
  source_radius : staged.radius = staged.source.radius
  phase : match pending.phase with
    | .NeedsAnalysis => True
    | .Checked owned checkpoint => Nonempty (SavedAnalysis staged manifest owned) ∧
        CheckpointValid manifest owned checkpoint

theorem factory_invariant [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending : PendingGuardedDelay)
    (factoryBack : PendingGuardedDelay → StagedEpisodeDelay) (bounded : manifest.count.val ≤ 64)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (factory : PendingGuardedDelay.from_staged staged manifest request = ok (pending, factoryBack)) :
    Invariant staged manifest request pending := by
  obtain ⟨same, _, _⟩ := pending_from_staged_custody staged manifest request pending factoryBack factory
  obtain ⟨_, source_radius⟩ := stage_source_radius owner target limit rhs afterRhs endpoint
    afterEndpoint staged stageBack produced
  subst pending
  exact ⟨rfl, rfl, rfl, bounded, source_radius, trivial⟩

/-- Successful replacement discards the old paid prefix and starts the new analysis at zero. -/
theorem replacement_success_invariant (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending replaced : PendingGuardedDelay)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget) (back : AnalysisReturned → PendingGuardedDelay)
    (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, back, afterPolygon, afterCapture)) :
    Invariant staged manifest request replaced := by
  obtain ⟨owned, called, same, _, _⟩ := replace_success_custody pending slabs polygon afterPolygon
    capture afterCapture replaced back actual
  have saved : Nonempty (SavedAnalysis staged manifest owned) := by
    apply saved_analysis_returned staged manifest owned slabs polygon afterPolygon capture afterCapture
    simpa only [valid.staged_retained, valid.manifest_retained] using called
  subst replaced
  exact ⟨valid.staged_retained, valid.manifest_retained, valid.request_retained,
    valid.bounded, valid.source_radius, saved, by
      change (0#usize).val ≤ manifest.count.val ∧ Covered manifest owned 0 (0#usize).val
      exact ⟨by scalar_tac, covered_empty manifest owned 0⟩⟩

theorem replacement_refusal_invariant (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay) (refusal : GuardedAnalysisRefusal)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget) (back : AnalysisReturned → PendingGuardedDelay)
    (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Err refusal, back, afterPolygon, afterCapture)) :
    Invariant staged manifest request refusal.pending := by
  rw [(replace_refusal_custody pending slabs polygon afterPolygon capture afterCapture refusal back actual).1]
  exact valid

theorem stopped_checkpoint_valid (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (saved : SavedAnalysis staged manifest owned)
    (start : Std.Usize) (budget updated : CellGuardBudget) (error : ManifestCheckError)
    (bounded : manifest.count.val ≤ 64) (inside : start.val ≤ manifest.count.val)
    (prior : Covered manifest owned 0 start.val)
    (called : Manifest.check_owned_from manifest start owned budget = ok (.Err error, updated)) :
    CheckpointValid manifest owned (stoppingCheckpoint error) := by
  have covered_prefix := returned_prefix manifest saved.execution.bound owned start budget updated (.Err error)
    bounded inside saved.execution.bound_admitted saved.execution.correspondence prior called
  cases error with
  | Unresolved entry slab =>
    have stop := unresolved_stop manifest saved.execution.bound owned start entry slab budget updated
      bounded saved.execution.bound_admitted saved.execution.correspondence called
    exact ⟨stop.original, covered_prefix.2.2, start, budget, updated, called⟩
  | Guard entry error =>
    by_cases exhausted : error = .Exhausted
    · subst error
      exact ⟨covered_prefix.2.1, covered_prefix.2.2⟩
    · have stop := paid_guard_stop manifest saved.execution.bound owned start entry budget updated error
        bounded saved.execution.bound_admitted saved.execution.correspondence exhausted called
      have checkpoint : stoppingCheckpoint (.Guard entry error) = .GuardRefused entry error := by
        cases error <;> first | rfl | exact False.elim (exhausted rfl)
      rw [checkpoint]
      exact ⟨exhausted, stop.2.1, covered_prefix.2.2, start, budget, updated, called⟩

/-- Resume retains provenance while extending only the suffix authorized by its saved cursor. -/
theorem resume_pending_invariant (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending resumed : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (back : GuardedDelayProgress → PendingGuardedDelay)
    (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
    Invariant staged manifest request resumed := by
  by_cases idle : NoGuardWork pending.phase
  · have same := (resume_no_guard_work pending budget afterBudget (.Pending resumed) back idle actual).1
    have identical : resumed = pending := GuardedDelayProgress.Pending.inj same
    simpa only [identical] using valid
  · cases phase : pending.phase with
    | NeedsAnalysis => exact False.elim (idle (by simp only [phase, NoGuardWork]))
    | Checked owned checkpoint =>
      cases checkpoint with
      | Unresolved entry slab => exact False.elim (idle (by simp only [phase, NoGuardWork]))
      | GuardRefused entry error => exact False.elim (idle (by simp only [phase, NoGuardWork]))
      | Unpaid entry =>
        have checked : Nonempty (SavedAnalysis staged manifest owned) ∧
            CheckpointValid manifest owned (.Unpaid entry) := by simpa only [phase] using valid.phase
        obtain ⟨saved⟩ := checked.1
        obtain ⟨error, called, same⟩ := resume_unpaid_pending_custody pending resumed owned entry budget
          afterBudget back phase actual
        have stopped : CheckpointValid manifest owned (stoppingCheckpoint error) := by
          apply stopped_checkpoint_valid staged manifest owned saved entry budget afterBudget error
            valid.bounded checked.2.1 checked.2.2
          simpa only [valid.manifest_retained] using called
        subst resumed
        exact ⟨valid.staged_retained, valid.manifest_retained, valid.request_retained,
          valid.bounded, valid.source_radius, ⟨saved⟩, stopped⟩

/-- Admitted saved analysis makes resume total, including exhaustion and paid terminal no-ops. -/
theorem resume_total (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (pending : PendingGuardedDelay) (budget : CellGuardBudget)
    (valid : Invariant staged manifest request pending) :
    ∃ returned back updated, PendingGuardedDelay.resume pending budget = ok (returned, back, updated) := by
  cases phase : pending.phase with
  | NeedsAnalysis =>
    simp only [PendingGuardedDelay.resume, phase]
    exact ⟨_, _, _, rfl⟩
  | Checked owned checkpoint =>
    cases checkpoint with
    | Unresolved entry slab =>
      simp only [PendingGuardedDelay.resume, phase]
      exact ⟨_, _, _, rfl⟩
    | GuardRefused entry error =>
      simp only [PendingGuardedDelay.resume, phase]
      exact ⟨_, _, _, rfl⟩
    | Unpaid entry =>
      have checked : Nonempty (SavedAnalysis staged manifest owned) ∧
          CheckpointValid manifest owned (.Unpaid entry) := by simpa only [phase] using valid.phase
      obtain ⟨saved⟩ := checked.1
      obtain ⟨result, updated, frames, called, _, _⟩ := check_spec manifest entry saved.execution.bound owned
        budget valid.bounded saved.execution.bound_admitted saved.execution.correspondence
      have called' : Manifest.check_owned_from pending.manifest entry owned budget = ok (result, updated) := by
        simpa only [valid.manifest_retained] using called
      cases result with
      | Ok done =>
        cases done
        obtain ⟨interval, captured⟩ := capture_owned_total staged manifest owned saved.execution.bound
          saved.execution.bound_admitted saved.execution.correspondence
        have captured' : GuardedInterval.capture_owned pending.staged pending.manifest owned = ok interval := by
          simpa only [valid.staged_retained, valid.manifest_retained] using captured
        simp only [PendingGuardedDelay.resume, phase, called', captured', bind_tc_ok]
        exact ⟨_, _, _, rfl⟩
      | Err error =>
        cases error with
        | Unresolved entry slab =>
          simp only [PendingGuardedDelay.resume, phase, called', bind_tc_ok]
          exact ⟨_, _, _, rfl⟩
        | Guard entry error =>
          cases error <;> simp only [PendingGuardedDelay.resume, phase, called', bind_tc_ok] <;>
            exact ⟨_, _, _, rfl⟩

/-- Finite normal-return history admits only the actual private factory and consuming methods. -/
inductive History (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest) :
    PendingGuardedDelay → Prop
  | initial (pending : PendingGuardedDelay) (back : PendingGuardedDelay → StagedEpisodeDelay)
      (called : PendingGuardedDelay.from_staged staged manifest request = ok (pending, back)) :
      History staged manifest request pending
  | replacement (pending replaced : PendingGuardedDelay) (slabs : Slice PolygonSlab)
      (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
      (back : AnalysisReturned → PendingGuardedDelay) (prior : History staged manifest request pending)
      (called : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
        ok (.Ok replaced, back, afterPolygon, afterCapture)) : History staged manifest request replaced
  | refusal (pending : PendingGuardedDelay) (refusal : GuardedAnalysisRefusal) (slabs : Slice PolygonSlab)
      (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
      (back : AnalysisReturned → PendingGuardedDelay) (prior : History staged manifest request pending)
      (called : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
        ok (.Err refusal, back, afterPolygon, afterCapture)) : History staged manifest request refusal.pending
  | resume (pending resumed : PendingGuardedDelay) (budget afterBudget : CellGuardBudget)
      (back : GuardedDelayProgress → PendingGuardedDelay) (prior : History staged manifest request pending)
      (called : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
      History staged manifest request resumed

/-- Actual factories and consuming calls retain their context without a manifest bound. -/
theorem History.retained_context (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) :
    pending.staged = staged ∧ pending.manifest = manifest ∧ pending.request = request := by
  induction history with
  | initial pending back called =>
    rw [(pending_from_staged_custody staged manifest request pending back called).1]
    exact ⟨rfl, rfl, rfl⟩
  | replacement pending replaced slabs polygon afterPolygon capture afterCapture back prior called ih =>
    obtain ⟨_, _, same, _, _⟩ := replace_success_custody pending slabs polygon afterPolygon
      capture afterCapture replaced back called
    rw [same]
    exact ih
  | refusal pending refusal slabs polygon afterPolygon capture afterCapture back prior called ih =>
    rw [(replace_refusal_custody pending slabs polygon afterPolygon capture afterCapture refusal back called).1]
    exact ih
  | resume pending resumed budget afterBudget back prior called ih =>
    have custody := (resume_returned_custody pending budget afterBudget (.Pending resumed) back called).1
    have fields := custody.pending_fields resumed rfl
    exact ⟨custody.staged.trans ih.1, fields.1.trans ih.2.1, fields.2.trans ih.2.2⟩

theorem history_invariant [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending : PendingGuardedDelay)
    (bounded : manifest.count.val ≤ 64)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (history : History staged manifest request pending) : Invariant staged manifest request pending := by
  induction history with
  | initial pending back called =>
    exact factory_invariant owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
      manifest request pending back bounded produced called
  | replacement pending replaced slabs polygon afterPolygon capture afterCapture back prior called ih =>
    exact replacement_success_invariant staged manifest request pending replaced slabs polygon afterPolygon
      capture afterCapture back ih called
  | refusal pending refusal slabs polygon afterPolygon capture afterCapture back prior called ih =>
    exact replacement_refusal_invariant staged manifest request pending refusal slabs polygon afterPolygon
      capture afterCapture back ih called
  | resume pending resumed budget afterBudget back prior called ih =>
    exact resume_pending_invariant staged manifest request pending resumed budget afterBudget back ih called

/-- Ready retains the source, copied slabs and complete paid coverage of the frozen manifest. -/
structure ReadyEvidence (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) where
  owned : OwnedPolygonBound
  saved : SavedAnalysis staged manifest owned
  staged_retained : prepared.staged = staged
  covered : Covered manifest owned 0 manifest.count.val
  custody : OwnedReceiptCustody staged manifest owned saved.execution.bound prepared.interval
  source_retained : prepared.interval.source = staged.source

theorem resume_ready_evidence (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay) (prepared : PreparedGuardedDelay)
    (budget afterBudget : CellGuardBudget) (back : GuardedDelayProgress → PendingGuardedDelay)
    (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, afterBudget)) :
    Nonempty (ReadyEvidence staged manifest prepared) := by
  obtain ⟨staged_same, _, owned, entry, phase, called, captured⟩ :=
    resume_ready_custody pending budget afterBudget prepared back actual
  have checked : Nonempty (SavedAnalysis staged manifest owned) ∧
      CheckpointValid manifest owned (.Unpaid entry) := by simpa only [phase] using valid.phase
  obtain ⟨saved⟩ := checked.1
  have called' : Manifest.check_owned_from manifest entry owned budget = ok (.Ok (), afterBudget) := by
    simpa only [valid.manifest_retained] using called
  have covered_prefix := returned_prefix manifest saved.execution.bound owned entry budget afterBudget (.Ok ())
    valid.bounded checked.2.1 saved.execution.bound_admitted saved.execution.correspondence checked.2.2 called'
  have captured' : GuardedInterval.capture_owned staged manifest owned = ok prepared.interval := by
    simpa only [valid.staged_retained, valid.manifest_retained] using captured
  have custody := capture_owned_same_bound staged manifest owned saved.execution.bound prepared.interval
    saved.execution.bound_admitted saved.execution.correspondence captured'
  have source_same : prepared.interval.source = staged.source := by
    rw [custody.source, saved_analysis_inherited staged manifest owned saved, valid.source_radius]
  exact ⟨⟨owned, saved, staged_same.trans valid.staged_retained, covered_prefix.2.2, custody, source_same⟩⟩

/-- Each total resume returns either another valid owner or fully covered Ready evidence. -/
theorem resume_total_evidence (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (pending : PendingGuardedDelay) (budget : CellGuardBudget)
    (valid : Invariant staged manifest request pending) :
    ∃ returned back updated, PendingGuardedDelay.resume pending budget = ok (returned, back, updated) ∧
      match returned with
      | .Pending resumed => Invariant staged manifest request resumed
      | .Ready prepared => Nonempty (ReadyEvidence staged manifest prepared) := by
  obtain ⟨returned, back, updated, called⟩ := resume_total staged manifest request pending budget valid
  refine ⟨returned, back, updated, called, ?_⟩
  cases returned with
  | Pending resumed => exact resume_pending_invariant staged manifest request pending resumed budget updated back valid called
  | Ready prepared => exact resume_ready_evidence staged manifest request pending prepared budget updated back valid called

/-- Ready after any finite actual history derives its own source and paid-prefix provenance. -/
theorem history_ready_evidence [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending : PendingGuardedDelay)
    (prepared : PreparedGuardedDelay) (budget afterBudget : CellGuardBudget)
    (back : GuardedDelayProgress → PendingGuardedDelay) (bounded : manifest.count.val ≤ 64)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (history : History staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, afterBudget)) :
    Nonempty (ReadyEvidence staged manifest prepared) := by
  exact resume_ready_evidence staged manifest request pending prepared budget afterBudget back
    (history_invariant owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
      manifest request pending bounded produced history) actual

theorem ready_every_original_guard (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    ∀ entry, entry < manifest.count.val → ∀ slab, slab < ready.saved.execution.bound.slabs.val.length →
      PolygonCellGuard.cellUpper ready.saved.execution.bound (boundaryAt manifest entry).cell slab <
        PolygonCellGuard.wordValue (boundaryAt manifest entry).threshold.bits := by
  intro entry inside
  exact covered_strictly_below manifest ready.saved.execution.bound ready.owned 0 manifest.count.val
    ready.saved.execution.bound_admitted ready.saved.execution.correspondence ready.covered entry
    (Nat.zero_le _) inside

/-- Actual staging supplies commit credit; commit installs the already retained candidate. -/
theorem produced_ready_commit [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (prepared : PreparedGuardedDelay)
    (ready : ReadyEvidence staged manifest prepared)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint)) :
    ∃ remaining,
      PreparedGuardedDelay.commit prepared =
        ok (GuardedInterval.committedReceipt prepared, GuardedInterval.committedPrepared prepared remaining) ∧
      remaining.val + 1 = staged.prepared.prepared.remaining.val ∧
      (GuardedInterval.committedPrepared prepared remaining).interval = prepared.interval ∧
      (GuardedInterval.committedPrepared prepared remaining).staged.prepared.prepared.state =
        staged.prepared.prepared.candidate ∧
      (GuardedInterval.committedPrepared prepared remaining).staged.radius = staged.snapshot.radius ∧
      (GuardedInterval.committedPrepared prepared remaining).staged.elapsed = staged.snapshot.elapsed ∧
      (GuardedInterval.committedPrepared prepared remaining).staged.ordinal = staged.snapshot.ordinal ∧
      (GuardedInterval.committedPrepared prepared remaining).staged.packet = staged.snapshot.status ∧
      prepared.interval.source = staged.source := by
  obtain ⟨work, paid, positive, coherent, state, allowance, source, attempts, accepted,
    actions, marking, backward⟩ := Navier.Verification.EpisodeProducer.stage_success_custody owner target
      limit rhs afterRhs endpoint afterEndpoint staged stageBack produced
  obtain ⟨remaining, committed, debit⟩ := GuardedInterval.guarded_commit_spec prepared
    (by simpa only [ready.staged_retained] using positive)
  have actual_commit : PreparedGuardedDelay.commit prepared =
      ok (GuardedInterval.committedReceipt prepared, GuardedInterval.committedPrepared prepared remaining) := by
    rw [Navier.Verification.EpisodeProducer.guarded_commit_shared]
    exact committed
  refine ⟨remaining, actual_commit, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ready.source_retained⟩
  · simpa only [ready.staged_retained] using debit
  · simp only [GuardedInterval.committedPrepared, GuardedInterval.committedStaged, ready.staged_retained]
  · simpa only [GuardedInterval.committedPrepared, GuardedInterval.committedStaged,
      ready.staged_retained] using coherent.radius
  · simpa only [GuardedInterval.committedPrepared, GuardedInterval.committedStaged,
      ready.staged_retained] using coherent.elapsed
  · simpa only [GuardedInterval.committedPrepared, GuardedInterval.committedStaged,
      ready.staged_retained] using coherent.ordinal
  · simpa only [GuardedInterval.committedPrepared, GuardedInterval.committedStaged,
      ready.staged_retained] using coherent.packet

end Navier.Verification.GuardedContinuationInvariant

/-- info: 'Navier.Verification.GuardedContinuationInvariant.saved_analysis_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.saved_analysis_returned

/-- info: 'Navier.Verification.GuardedContinuationInvariant.saved_analysis_inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.saved_analysis_inherited

/-- info: 'Navier.Verification.GuardedContinuationInvariant.factory_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.factory_invariant

/-- info: 'Navier.Verification.GuardedContinuationInvariant.replacement_success_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.replacement_success_invariant

/-- info: 'Navier.Verification.GuardedContinuationInvariant.replacement_refusal_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.replacement_refusal_invariant

/-- info: 'Navier.Verification.GuardedContinuationInvariant.stopped_checkpoint_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.stopped_checkpoint_valid

/-- info: 'Navier.Verification.GuardedContinuationInvariant.resume_pending_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.resume_pending_invariant

/-- info: 'Navier.Verification.GuardedContinuationInvariant.resume_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.resume_total

/-- info: 'Navier.Verification.GuardedContinuationInvariant.history_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.history_invariant

/-- info: 'Navier.Verification.GuardedContinuationInvariant.resume_ready_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.resume_ready_evidence

/-- info: 'Navier.Verification.GuardedContinuationInvariant.resume_total_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.resume_total_evidence

/-- info: 'Navier.Verification.GuardedContinuationInvariant.history_ready_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.history_ready_evidence

/-- info: 'Navier.Verification.GuardedContinuationInvariant.ready_every_original_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.ready_every_original_guard

/-- info: 'Navier.Verification.GuardedContinuationInvariant.produced_ready_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuationInvariant.produced_ready_commit
