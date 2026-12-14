import Navier.Verification.GuardedContinuationInvariant
import Navier.Verification.GuardedRunReplacementTotality

/-! Original producer admission follows the actual continuation history. -/
namespace Navier.Verification.GuardedRunHistory

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open GuardedInterval (InputCapture stagedView)
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunReplacementTotality (SlabsValid CheckTrace)
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- Admission comes from the original producer, including after replacement and resume. -/
theorem pending_admission (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) :
    Nonempty (InputCapture (stagedView pending.staged pending.manifest)) ∧
      Duration.Valid pending.staged.prepared.assessment.duration := by
  have valid := history_invariant owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
    manifest request pending bounded produced history
  constructor
  · simpa only [valid.staged_retained, valid.manifest_retained] using
      Navier.Verification.GuardedRunInputs.produced_input_capture owner target limit rhs afterRhs
        endpoint afterEndpoint staged stageBack manifest produced
  · simpa only [valid.staged_retained] using
      Navier.Verification.GuardedRunInputs.produced_duration_valid owner target limit rhs afterRhs
        endpoint afterEndpoint staged stageBack produced

/-- Every reached checker result keeps its budgets, loan continuation and successor history. -/
theorem replace_analysis_total (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (slabs_valid : SlabsValid slabs) :
    ∃ checked returned back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture = ok (returned, back, updated, final) ∧
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (checked, updated, final) ∧
      CheckTrace (stagedView pending.staged pending.manifest) slabs polygon capture checked updated final ∧
      (match checked with
        | .Ok analysis => returned = .Ok { pending with phase := .Checked analysis (.Unpaid 0#usize) }
        | .Err error => returned = .Err ⟨pending, error⟩) ∧
      back = replacementBackward pending returned ∧ back returned = pending ∧
      (match returned with
        | .Ok replaced => History staged manifest request replaced
        | .Err refusal => History staged manifest request refusal.pending) := by
  obtain ⟨⟨input⟩, duration⟩ := pending_admission owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced pending history
  obtain ⟨checked, returned, back, updated, final, called, helper, trace, shape, backward, restored⟩ :=
    Navier.Verification.GuardedRunReplacementTotality.replace_analysis_total
      pending slabs polygon capture input duration slabs_valid
  refine ⟨checked, returned, back, updated, final, called, helper, trace, shape, backward, restored, ?_⟩
  cases returned with
  | Ok replaced =>
    exact History.replacement pending replaced slabs polygon updated capture final back history called
  | Err refusal =>
    exact History.refusal pending refusal slabs polygon updated capture final back history called

/-- Pending extends the actual history; Ready carries the original source and paid coverage. -/
theorem resume_total (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (budget : CellGuardBudget) :
    ∃ returned back updated,
      PendingGuardedDelay.resume pending budget = ok (returned, back, updated) ∧
      back = resumeBackward pending returned ∧ back returned = pending ∧
      (match returned with
        | .Pending resumed => History staged manifest request resumed
        | .Ready prepared => Nonempty (ReadyEvidence staged manifest prepared)) := by
  have valid := history_invariant owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
    manifest request pending bounded produced history
  obtain ⟨returned, back, updated, called, evidence⟩ :=
    Navier.Verification.GuardedContinuationInvariant.resume_total_evidence
      staged manifest request pending budget valid
  obtain ⟨custody, restored⟩ := resume_returned_custody pending budget updated returned back called
  refine ⟨returned, back, updated, called, custody.backward, restored, ?_⟩
  cases returned with
  | Pending resumed => exact History.resume pending resumed budget updated back history called
  | Ready prepared => exact evidence

end Produced

end Navier.Verification.GuardedRunHistory

/-- info: 'Navier.Verification.GuardedRunHistory.pending_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistory.pending_admission

/-- info: 'Navier.Verification.GuardedRunHistory.replace_analysis_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistory.replace_analysis_total

/-- info: 'Navier.Verification.GuardedRunHistory.resume_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistory.resume_total
