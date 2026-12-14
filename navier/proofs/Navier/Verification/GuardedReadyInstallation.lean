import Navier.Verification.EpisodeEndpoint
import Navier.Verification.GuardedReadyAbsence

/-! The same retained candidate has interval separation and an installed endpoint bound.
The field semantics use complete assessment words, never an assumed snapshot dimension.
Slab representation, the initial field family and outer native/public obligations remain explicit.
-/

namespace Navier.Verification.GuardedReadyInstallation

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory
open Navier.Verification.EpisodeProducer
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedReadyAbsence
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [NavierSource.PublicTypes]

/-- Both computations read the one staged report; another successful tuple supplies no association. -/
theorem same_report_words (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
    (manifest : Manifest) (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (evidence : EpisodeEndpoint.Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint) :
    ready.saved.execution.input.words = evidence.words := by
  have called := ready.saved.execution.input.words_called
  simp only [GuardedInterval.stagedView] at called
  exact Result.ok.inj (called.symm.trans evidence.report_words)

/-- The guard ring uses the assessed physical operator's exact cell and ordered rate words. -/
theorem analysis_ring_matches (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
    (manifest : Manifest) (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (evidence : EpisodeEndpoint.Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint) :
    Navier.Endpoint.Operator.Matches owner.physical.model (analysisRing staged manifest prepared ready) := by
  have words := same_report_words owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint evidence
  change ready.saved.execution.model.source.val.length = owner.physical.model.cells.val ∧
    ready.saved.execution.model.right_rate.bits = owner.physical.model.right_rate.bits ∧
    ready.saved.execution.model.left_rate.bits = owner.physical.model.left_rate.bits
  refine ⟨?_, ?_, ?_⟩
  · rw [ready.saved.execution.model_source, ready.saved.execution.input.source_length, words]
    exact evidence.matched.1
  · rw [ready.saved.execution.model_right, ready.saved.execution.input.right_retained, words]
    exact evidence.right_bits
  · rw [ready.saved.execution.model_left, ready.saved.execution.input.left_retained, words]
    exact evidence.left_bits

theorem same_analysis_ring (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
    (manifest : Manifest) (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (evidence : EpisodeEndpoint.Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint) :
    RhsAudit.inputRing evidence.words evidence.admitted = analysisRing staged manifest prepared ready :=
  Navier.Endpoint.Operator.matches_unique evidence.matched
    (analysis_ring_matches owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint evidence)

/-- The actual copied source bits identify Ready's semantic starting field. -/
theorem same_source_field (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
    (manifest : Manifest) (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (evidence : EpisodeEndpoint.Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint) :
    EpisodeEndpoint.field (analysisRing staged manifest prepared ready) owner.physical.state =
      sourceState staged manifest prepared ready := by
  letI := PolygonMeaning.instInhabitedFiniteBinary64
  have words := same_report_words owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint evidence
  let capture := ready.saved.execution.input
  ext cell
  have inside : cell.val < capture.source.val.length := by
    change cell.val < ready.saved.execution.input.source.val.length
    rw [← ready.saved.execution.model_source]
    exact cell.isLt
  have active : cell.val < capture.words.source.val.length := by
    rw [← capture.source_length]; exact inside
  have in_buffer : cell.val < capture.buffer.val.length := by
    rw [capture.buffer.property]
    change cell.val < 64
    have bounded := ready.saved.execution.bound_admitted.cells
    have length := ready.saved.execution.bound_source
    have small := cell.isLt
    change cell.val < ready.saved.execution.model.source.val.length at small
    rw [← length] at small
    omega
  have source_at : GuardedIntervalCapture.sourceAt capture.buffer cell.val = capture.source.val[cell.val] := by
    simp only [GuardedIntervalCapture.sourceAt, GuardedIntervalCapture.arrayAt,
      List.getElem?_eq_getElem in_buffer, Option.getD_some, capture.source_values, List.getElem_take]
  have copied := (capture.copied.decoded cell.val (Nat.zero_le _) active).2.1
  rw [source_at] at copied
  have copied' : capture.source.val[cell.val].bits = capture.words.source.val[cell.val]! := by
    simpa only [GuardedIntervalCapture.wordAt, List.getElem?_eq_getElem active, Option.getD_some,
      getElem!_pos capture.words.source.val cell.val active] using copied
  change RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref owner.physical.state.dissolved))
    (analysisRing staged manifest prepared ready).cells cell =
      PolygonMeaning.storedState (analysisRing staged manifest prepared ready) ready.saved.execution.model.source cell
  rw [← evidence.source_bits, ready.saved.execution.model_source]
  simp only [RhsAudit.storedField, PolygonMeaning.storedState, PolygonCellGuard.wordValue]
  change (Signed.signedWord evidence.words.source.val[cell.val]! : ℝ) / 2 ^ 1074 =
    (Signed.signedWord capture.source.val[cell.val]!.bits : ℝ) / 2 ^ 1074
  have words' : capture.words = evidence.words := words
  rw [getElem!_pos capture.source.val cell.val inside, copied', words']

omit [NavierSource.PublicTypes] in
theorem same_prepared_duration (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    AffineTime.elapsed staged.prepared.assessment.duration = preparedDuration prepared := by
  unfold preparedDuration
  rw [ready.custody.duration]
  rfl

/-- This bound names the retained numerical candidate, independently of the analysis terminal node. -/
theorem retained_candidate_error (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
    (manifest : Manifest) (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (evidence : EpisodeEndpoint.Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint) :
    Navier.Endpoint.distance
      (EpisodeEndpoint.field (analysisRing staged manifest prepared ready) staged.prepared.prepared.candidate)
      ((analysisRing staged manifest prepared ready).endpoint (preparedDuration prepared)
        (sourceState staged manifest prepared ready)) ≤ (OwnedEndpoint.radius staged.prepared.assessment : ℝ) := by
  have error := evidence.error
  rw [same_analysis_ring owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint evidence,
    same_source_field owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint evidence,
    same_prepared_duration staged manifest prepared ready] at error
  exact error

/-- Compose the actual last resume's six loans with the actual producer's continuation. -/
def continuingOwner (stageBack : StageReturned → EpisodeDelayOwner)
    (resumeBack : GuardedDelayProgress → PendingGuardedDelay)
    (prepared : PreparedGuardedDelay) (remaining : Std.U64) : EpisodeDelayOwner :=
  stageBack (.Ok (resumeBack (.Ready (GuardedInterval.committedPrepared prepared remaining))).staged)

structure Installation (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
    (manifest : Manifest) (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (budget afterBudget : CellGuardBudget) (stageBack : StageReturned → EpisodeDelayOwner)
    (resumeBack : GuardedDelayProgress → PendingGuardedDelay) where
  endpoint_evidence : EpisodeEndpoint.Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint
  remaining : Std.U64
  committed : PreparedGuardedDelay.commit prepared =
    ok (GuardedInterval.committedReceipt prepared, GuardedInterval.committedPrepared prepared remaining)
  accepted_paid : remaining.val + 1 = owner.physical.budget.accepted.val
  installed_state : (continuingOwner stageBack resumeBack prepared remaining).physical.state =
    staged.prepared.prepared.candidate
  installed_budget : (continuingOwner stageBack resumeBack prepared remaining).physical.budget = staged.snapshot.delays
  installed_radius : (continuingOwner stageBack resumeBack prepared remaining).radius = staged.snapshot.radius
  installed_elapsed : (continuingOwner stageBack resumeBack prepared remaining).elapsed = staged.snapshot.elapsed
  installed_ordinal : (continuingOwner stageBack resumeBack prepared remaining).ordinal.current = staged.snapshot.ordinal
  installed_packet : (continuingOwner stageBack resumeBack prepared remaining).packet = staged.snapshot.status
  immutable_model : (continuingOwner stageBack resumeBack prepared remaining).physical.model = owner.physical.model
  source_retained : prepared.interval.source = staged.source
  persistent_radius : PolygonMeaning.amountRadius staged.snapshot.radius =
    PolygonMeaning.amountRadius staged.source.radius + OwnedEndpoint.radius staged.prepared.assessment
  persistent_elapsed : (denote staged.snapshot.elapsed : ℝ) / 2 ^ 1074 =
    (denote staged.source.elapsed : ℝ) / 2 ^ 1074 + preparedDuration prepared
  declared : DeclaredBelow staged manifest prepared ready
  last_guard_paid : ∃ entry : Std.Usize, entry.val ≤ manifest.count.val ∧
    afterBudget.remaining.val + (manifest.count.val - entry.val) = budget.remaining.val
  installed_error : ∀ initial : Navier.Endpoint.State (analysisRing staged manifest prepared ready),
    Navier.Endpoint.distance (sourceState staged manifest prepared ready) initial ≤
      (PolygonMeaning.amountRadius staged.source.radius : ℝ) →
    Navier.Endpoint.distance
      (EpisodeEndpoint.field (analysisRing staged manifest prepared ready)
        (continuingOwner stageBack resumeBack prepared remaining).physical.state)
      ((analysisRing staged manifest prepared ready).endpoint (preparedDuration prepared) initial) ≤
      (PolygonMeaning.amountRadius (continuingOwner stageBack resumeBack prepared remaining).radius : ℝ)

/-- Whole-interval separation and propagated endpoint accuracy install the one retained candidate. -/
theorem produced_ready_installation [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limitWord : Std.U64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending : PendingGuardedDelay)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (budget afterBudget : CellGuardBudget) (resumeBack : GuardedDelayProgress → PendingGuardedDelay)
    (limit_origin : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (valid : Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, resumeBack, afterBudget))
    (coherent : PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready)) :
    Nonempty (Installation owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint
      budget afterBudget stageBack resumeBack) := by
  obtain ⟨evidence⟩ := EpisodeEndpoint.produced_endpoint_evidence owner target limitWord limit
    rhs afterRhs endpoint afterEndpoint staged stageBack limit_origin produced
  obtain ⟨work, attempted, positive, snapshot, state, allowance, source_delays,
    snapshot_attempts, snapshot_accepted, actions, marking, backward⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack produced
  obtain ⟨remaining, committed, accepted_paid, interval, installed, radius, elapsed, ordinal,
    packet, source⟩ := produced_ready_commit owner target limit rhs afterRhs endpoint afterEndpoint
      staged stageBack manifest prepared ready produced
  obtain ⟨custody, _⟩ := resume_returned_custody pending budget afterBudget (.Ready prepared) resumeBack actual
  have work_same : work = staged.snapshot.delays.attempts := by
    have paid : staged.snapshot.delays.attempts.val + 1 = owner.physical.budget.attempts.val := by
      simpa only [source_delays] using snapshot_attempts
    scalar_tac
  have remaining_same : remaining = staged.snapshot.delays.accepted := by scalar_tac
  have continued : continuingOwner stageBack resumeBack prepared remaining =
      { owner with
        physical := { owner.physical with state := staged.prepared.prepared.candidate, budget := staged.snapshot.delays },
        radius := staged.next.radius, elapsed := staged.next.elapsed,
        ordinal := { owner.ordinal with current := staged.next.ordinal }, packet := staged.next.packet } := by
    unfold continuingOwner
    rw [custody.backward, backward]
    simp only [resumeBackward, restorePending, GuardedInterval.restoredBorrowedFields,
      restoreEpisode, GuardedInterval.committedPrepared, GuardedInterval.committedStaged,
      ready.staged_retained, work_same, remaining_same]
  have source_capture := staged_source_capture owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack produced
  obtain ⟨radius_sum, elapsed_sum⟩ := EpisodeEndpoint.produced_history_update owner target limit
    rhs afterRhs endpoint afterEndpoint staged stageBack produced
  have persistent : PolygonMeaning.amountRadius staged.snapshot.radius =
      PolygonMeaning.amountRadius staged.source.radius + OwnedEndpoint.radius staged.prepared.assessment := by
    rw [← snapshot.radius, source_capture.radius]
    exact radius_sum
  have persistent_time : (denote staged.snapshot.elapsed : ℝ) / 2 ^ 1074 =
      (denote staged.source.elapsed : ℝ) / 2 ^ 1074 + preparedDuration prepared := by
    rw [← snapshot.elapsed, source_capture.elapsed, ← same_prepared_duration staged manifest prepared ready]
    exact elapsed_sum
  obtain ⟨_, _, analysis, entry, phase, checked, _⟩ :=
    resume_ready_custody pending budget afterBudget prepared resumeBack actual
  have checkpoint : Nonempty (SavedAnalysis staged manifest analysis) ∧ CheckpointValid manifest analysis (.Unpaid entry) := by
    simpa only [phase] using valid.phase
  obtain ⟨saved⟩ := checkpoint.1
  have checked' : Manifest.check_owned_from manifest entry analysis budget = ok (.Ok (), afterBudget) := by
    simpa only [valid.manifest_retained] using checked
  have guard_paid := Navier.Verification.OwnedManifest.successful_suffix manifest saved.execution.bound analysis entry
    budget afterBudget valid.bounded saved.execution.bound_admitted saved.execution.correspondence checked'
  refine ⟨⟨evidence, remaining, committed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, source,
    persistent, persistent_time, ready_declared_manifest_below staged manifest prepared ready coherent
      evidence.duration_valid, ⟨entry, checkpoint.2.1, guard_paid.1⟩, ?_⟩⟩
  · simpa only [allowance] using accepted_paid
  · rw [continued]
  · rw [continued]
  · rw [continued]; exact snapshot.radius
  · rw [continued]; exact snapshot.elapsed
  · rw [continued]; exact snapshot.ordinal
  · rw [continued]; exact snapshot.packet
  · rw [continued]
  · intro initial prior
    have local_bound := retained_candidate_error owner staged manifest prepared ready limitWord rhs afterRhs
      endpoint afterEndpoint evidence
    have nonnegative : 0 ≤ preparedDuration prepared := by unfold preparedDuration; positivity
    have propagated := (analysisRing staged manifest prepared ready).endpoint_error (preparedDuration prepared)
      nonnegative (sourceState staged manifest prepared ready) initial
      (EpisodeEndpoint.field (analysisRing staged manifest prepared ready) staged.prepared.prepared.candidate)
      (OwnedEndpoint.radius staged.prepared.assessment) (PolygonMeaning.amountRadius staged.source.radius)
      local_bound prior
    rw [continued]
    change Navier.Endpoint.distance
      (EpisodeEndpoint.field (analysisRing staged manifest prepared ready) staged.prepared.prepared.candidate)
      ((analysisRing staged manifest prepared ready).endpoint (preparedDuration prepared) initial) ≤
        (PolygonMeaning.amountRadius staged.next.radius : ℝ)
    rw [snapshot.radius, persistent, NNReal.coe_add]
    simpa only [add_comm] using propagated

/-- The actual factory and finite replacements/resumes derive Ready before installation. -/
theorem history_ready_installation [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limitWord : Std.U64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending : PendingGuardedDelay)
    (prepared : PreparedGuardedDelay) (budget afterBudget : CellGuardBudget)
    (resumeBack : GuardedDelayProgress → PendingGuardedDelay) (bounded : manifest.count.val ≤ 64)
    (limit_origin : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (history : History staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, resumeBack, afterBudget)) :
    ∃ ready : ReadyEvidence staged manifest prepared,
      PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready) →
        Nonempty (Installation owner staged manifest prepared ready limitWord rhs afterRhs endpoint afterEndpoint
          budget afterBudget stageBack resumeBack) := by
  have valid := history_invariant owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
    manifest request pending bounded produced history
  obtain ⟨ready⟩ := resume_ready_evidence staged manifest request pending prepared budget afterBudget resumeBack valid actual
  exact ⟨ready, produced_ready_installation owner target limitWord limit rhs afterRhs endpoint afterEndpoint staged stageBack
    manifest request pending prepared ready budget afterBudget resumeBack limit_origin produced valid actual⟩

end Navier.Verification.GuardedReadyInstallation

/-- info: 'Navier.Verification.GuardedReadyInstallation.same_report_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.same_report_words
/-- info: 'Navier.Verification.GuardedReadyInstallation.analysis_ring_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.analysis_ring_matches
/-- info: 'Navier.Verification.GuardedReadyInstallation.same_analysis_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.same_analysis_ring
/-- info: 'Navier.Verification.GuardedReadyInstallation.same_source_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.same_source_field
/-- info: 'Navier.Verification.GuardedReadyInstallation.same_prepared_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.same_prepared_duration
/-- info: 'Navier.Verification.GuardedReadyInstallation.retained_candidate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.retained_candidate_error
/-- info: 'Navier.Verification.GuardedReadyInstallation.continuingOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.continuingOwner
/-- info: 'Navier.Verification.GuardedReadyInstallation.Installation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.Installation
/-- info: 'Navier.Verification.GuardedReadyInstallation.produced_ready_installation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.produced_ready_installation
/-- info: 'Navier.Verification.GuardedReadyInstallation.history_ready_installation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyInstallation.history_ready_installation
