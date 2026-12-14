import Navier.Verification.GuardedRunHistory
import Navier.Verification.GuardedRunReplacementTotalityRegressions

namespace Navier.Verification.GuardedRunHistoryRegressions

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open GuardedInterval (InputCapture stagedView analysisAt)
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunReplacementTotality (SlabsValid CheckTrace replace_call_from_check)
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

theorem replacement_after_refusal_and_pending_resume (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (refusedSlabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (refusal : GuardedAnalysisRefusal) (refusalBack : AnalysisReturned → PendingGuardedDelay)
    (refused : PendingGuardedDelay.replace_analysis pending refusedSlabs polygon capture =
      ok (.Err refusal, refusalBack, afterPolygon, afterCapture))
    (budget : CellGuardBudget) (slabs : Slice PolygonSlab) (slabs_valid : SlabsValid slabs) :
    ∃ progress resumeBack afterBudget,
      PendingGuardedDelay.resume refusal.pending budget = ok (progress, resumeBack, afterBudget) ∧
      resumeBack = resumeBackward refusal.pending progress ∧ resumeBack progress = refusal.pending ∧
      (match progress with
        | .Pending resumed =>
          ∃ checked returned back updated final,
            PendingGuardedDelay.replace_analysis resumed slabs afterPolygon afterCapture =
              ok (returned, back, updated, final) ∧
            IntervalSource.check_owned_analysis (stagedView resumed.staged resumed.manifest)
              slabs afterPolygon afterCapture = ok (checked, updated, final) ∧
            CheckTrace (stagedView resumed.staged resumed.manifest)
              slabs afterPolygon afterCapture checked updated final ∧
            (match checked with
              | .Ok analysis => returned = .Ok { resumed with phase := .Checked analysis (.Unpaid 0#usize) }
              | .Err error => returned = .Err ⟨resumed, error⟩) ∧
            back = replacementBackward resumed returned ∧ back returned = resumed ∧
            (match returned with
              | .Ok replaced => History staged manifest request replaced
              | .Err nextRefusal => History staged manifest request nextRefusal.pending)
        | .Ready prepared => Nonempty (ReadyEvidence staged manifest prepared)) := by
  have refused_history := History.refusal pending refusal refusedSlabs polygon afterPolygon
    capture afterCapture refusalBack history refused
  obtain ⟨progress, resumeBack, afterBudget, resumeCalled, backwards, restored, next⟩ :=
    GuardedRunHistory.resume_total owner target limit rhs afterRhs endpoint afterEndpoint
      staged stageBack manifest request bounded produced refusal.pending refused_history budget
  refine ⟨progress, resumeBack, afterBudget, resumeCalled, backwards, restored, ?_⟩
  cases progress with
  | Pending resumedPending =>
    exact GuardedRunHistory.replace_analysis_total owner target limit rhs afterRhs endpoint afterEndpoint
      staged stageBack manifest request bounded produced resumedPending next slabs afterPolygon afterCapture slabs_valid
  | Ready prepared => exact next

theorem actual_bad_count_refusal (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (slabs_valid : SlabsValid slabs)
    (bad : slabs.val.length = 0 ∨ 8 < slabs.val.length) :
    ∃ error back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture =
        ok (.Err ⟨pending, error⟩, back, updated, final) ∧
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (.Err error, updated, final) ∧
      back = replacementBackward pending (.Err ⟨pending, error⟩) ∧
      back (.Err ⟨pending, error⟩) = pending ∧ History staged manifest request pending := by
  obtain ⟨⟨input⟩, duration⟩ := GuardedRunHistory.pending_admission owner target limit rhs afterRhs
    endpoint afterEndpoint staged stageBack manifest request bounded produced pending history
  obtain ⟨error, updated, final, helper⟩ :=
    GuardedRunReplacementTotalityRegressions.actual_bad_count
      (stagedView pending.staged pending.manifest) slabs polygon capture input duration slabs_valid bad
  obtain ⟨returned, back, called⟩ := replace_call_from_check
    pending slabs polygon updated capture final (.Err error) helper
  obtain ⟨observed, observed_call, shape, backwards⟩ := replace_analysis_returned
    pending slabs polygon updated capture final returned back called
  have same : observed = .Err error :=
    congrArg Prod.fst (Result.ok.inj (observed_call.symm.trans helper))
  have refused : returned = .Err ⟨pending, error⟩ := by simpa only [same] using shape
  subst returned
  have restored := (replace_refusal_custody
    pending slabs polygon updated capture final ⟨pending, error⟩ back called).2.1
  have next := History.refusal pending ⟨pending, error⟩ slabs polygon updated capture final back history called
  exact ⟨error, back, updated, final, called, helper, backwards, restored, next⟩

theorem actual_empty_input_refusal (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (empty : slabs.val = []) :
    ∃ error back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture =
        ok (.Err ⟨pending, error⟩, back, updated, final) ∧
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (.Err error, updated, final) ∧
      back = replacementBackward pending (.Err ⟨pending, error⟩) ∧
      back (.Err ⟨pending, error⟩) = pending ∧ History staged manifest request pending := by
  have coherent : SlabsValid slabs := by
    intro index inside
    simp only [empty, List.length_nil, Nat.not_lt_zero] at inside
  exact actual_bad_count_refusal owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
    manifest request bounded produced pending history slabs polygon capture coherent
    (Or.inl (by simp only [empty, List.length_nil]))

theorem actual_bad_dimensions_refusal (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (slabs_valid : SlabsValid slabs)
    (index : Nat) (inside : index < slabs.val.length)
    (bad : (analysisAt slabs index).endpoint.val.length ≠ pending.staged.prepared.assessment.audit.cells.val) :
    ∃ error back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture =
        ok (.Err ⟨pending, error⟩, back, updated, final) ∧
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (.Err error, updated, final) ∧
      back = replacementBackward pending (.Err ⟨pending, error⟩) ∧
      back (.Err ⟨pending, error⟩) = pending ∧ History staged manifest request pending := by
  obtain ⟨⟨input⟩, duration⟩ := GuardedRunHistory.pending_admission owner target limit rhs afterRhs
    endpoint afterEndpoint staged stageBack manifest request bounded produced pending history
  have bad_source : (analysisAt slabs index).endpoint.val.length ≠ input.source.val.length := by
    intro same
    exact bad (same.trans (input.source_length.trans input.words_length))
  obtain ⟨error, updated, final, helper⟩ :=
    GuardedRunReplacementTotalityRegressions.actual_bad_dimensions
      (stagedView pending.staged pending.manifest) slabs polygon capture input duration
      slabs_valid index inside bad_source
  obtain ⟨returned, back, called⟩ := replace_call_from_check
    pending slabs polygon updated capture final (.Err error) helper
  obtain ⟨observed, observed_call, shape, backwards⟩ := replace_analysis_returned
    pending slabs polygon updated capture final returned back called
  have same : observed = .Err error :=
    congrArg Prod.fst (Result.ok.inj (observed_call.symm.trans helper))
  have refused : returned = .Err ⟨pending, error⟩ := by simpa only [same] using shape
  subst returned
  have restored := (replace_refusal_custody
    pending slabs polygon updated capture final ⟨pending, error⟩ back called).2.1
  have next := History.refusal pending ⟨pending, error⟩ slabs polygon updated capture final back history called
  exact ⟨error, back, updated, final, called, helper, backwards, restored, next⟩

theorem current_association_cannot_be_substituted (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (candidate : StagedEpisodeDelay) :
    (candidate ≠ staged → pending.staged ≠ candidate) ∧
      (candidate.source ≠ staged.source → pending.staged.source ≠ candidate.source) := by
  have valid := history_invariant owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
    manifest request pending bounded produced history
  constructor
  · intro different same
    exact different (same.symm.trans valid.staged_retained)
  · intro different same
    exact different (by simpa only [valid.staged_retained] using same.symm)

theorem same_returned_payload_restores_prior_owner (pending : PendingGuardedDelay)
    (history : History staged manifest request pending) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (slabs_valid : SlabsValid slabs) :
    ∃ returned back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture = ok (returned, back, updated, final) ∧
      back = replacementBackward pending returned ∧ back returned = pending ∧
      (∀ replaced, returned = .Ok replaced → replaced ≠ pending → back returned ≠ replaced) ∧
      (∀ refusal, returned = .Err refusal → back returned = refusal.pending) := by
  obtain ⟨checked, returned, back, updated, final, called, helper, trace, shape, backwards, restored, next⟩ :=
    GuardedRunHistory.replace_analysis_total owner target limit rhs afterRhs endpoint afterEndpoint
      staged stageBack manifest request bounded produced pending history slabs polygon capture slabs_valid
  refine ⟨returned, back, updated, final, called, backwards, restored, ?_, ?_⟩
  · intro replaced returned_same different substituted
    exact different (substituted.symm.trans restored)
  · intro refusal returned_same
    have custody := replace_refusal_custody pending slabs polygon updated capture final refusal back
      (by simpa only [returned_same] using called)
    exact restored.trans custody.1.symm

end Produced

end Navier.Verification.GuardedRunHistoryRegressions

/-- info: 'Navier.Verification.GuardedRunHistoryRegressions.replacement_after_refusal_and_pending_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistoryRegressions.replacement_after_refusal_and_pending_resume

/-- info: 'Navier.Verification.GuardedRunHistoryRegressions.actual_bad_count_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistoryRegressions.actual_bad_count_refusal

/-- info: 'Navier.Verification.GuardedRunHistoryRegressions.actual_empty_input_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistoryRegressions.actual_empty_input_refusal

/-- info: 'Navier.Verification.GuardedRunHistoryRegressions.actual_bad_dimensions_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistoryRegressions.actual_bad_dimensions_refusal

/-- info: 'Navier.Verification.GuardedRunHistoryRegressions.current_association_cannot_be_substituted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistoryRegressions.current_association_cannot_be_substituted

/-- info: 'Navier.Verification.GuardedRunHistoryRegressions.same_returned_payload_restores_prior_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunHistoryRegressions.same_returned_payload_restores_prior_owner
