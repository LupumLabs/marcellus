import Navier.Verification.GuardedExecution

/-! Restoration, spent work and original-family controls for actual mixed executions. -/

namespace Navier.Verification.GuardedExecutionRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.reference_episode hybrid.reference_episode.guarded
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.Verification.EpisodeCancellation
open Navier.Verification.GuardedReadyRun
open Navier.Verification.GuardedExecution
open scoped NNReal

set_option autoImplicit false

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem prospective_candidate_cannot_be_installed_by_cancellation {source : EpisodeDelayOwner}
    (stage : CanceledStage source)
    (different : source.physical.state ≠ stage.staged.prepared.prepared.candidate) :
    stage.next.physical.state ≠ stage.staged.prepared.prepared.candidate := by
  rw [stage.state_retained]
  exact different

theorem cancellation_cannot_advance_radius {source : EpisodeDelayOwner} (stage : CanceledStage source)
    (changed : stage.staged.next.radius ≠ source.radius) : stage.next.radius ≠ stage.staged.next.radius := by
  rw [stage.radius_retained]
  exact Ne.symm changed

theorem cancellation_cannot_advance_elapsed {source : EpisodeDelayOwner} (stage : CanceledStage source)
    (changed : stage.staged.next.elapsed ≠ source.elapsed) : stage.next.elapsed ≠ stage.staged.next.elapsed := by
  rw [stage.elapsed_retained]
  exact Ne.symm changed

theorem cancellation_cannot_refund_attempt {source : EpisodeDelayOwner} (stage : CanceledStage source) :
    stage.next.physical.budget.attempts.val < source.physical.budget.attempts.val := by
  have paid := stage.attempt_paid
  omega

theorem cancellation_cannot_spend_accepted_credit {source : EpisodeDelayOwner} (stage : CanceledStage source) :
    ¬stage.next.physical.budget.accepted.val < source.physical.budget.accepted.val := by
  rw [stage.accepted_retained]
  exact lt_irrefl _

/-- Copying an owner with the old attempt budget cannot satisfy the actual restored handoff. -/
theorem wrong_restored_owner_excludes_handoff {source : EpisodeDelayOwner} (stage : CanceledStage source)
    (wrong : EpisodeDelayOwner) (refunded : wrong.physical.budget.attempts = source.physical.budget.attempts) :
    wrong ≠ stage.next := by
  intro replaced
  have paid := stage.attempt_paid
  have old := congrArg (fun value : Std.U64 => value.val) refunded
  have substituted := congrArg (fun owner : EpisodeDelayOwner => owner.physical.budget.attempts.val) replaced
  omega

theorem canceled_only_has_zero_trace_increment {source target : EpisodeDelayOwner}
    (execution : Execution source target) (none : execution.acceptedCount = 0)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches source.physical.model ring) :
    (execution.toTrace ring matched).elapsed = 0 ∧ (execution.toTrace ring matched).radius = 0 := by
  rw [execution.trace_elapsed, execution.trace_radius]
  exact ⟨(execution.canceled_only none).1, (execution.canceled_only none).2.1⟩

/-- Following acceptance uses the family at the original source, through the spent-work restoration. -/
theorem accepted_after_cancellation_keeps_original_family {source : EpisodeDelayOwner}
    (stage : CanceledStage source) (edge : AcceptedEdge stage.next)
    (initial : Navier.Endpoint.State stage.ring)
    (compatible : Navier.Endpoint.distance (EpisodeEndpoint.field stage.ring source.physical.state) initial ≤
      (PolygonMeaning.amountRadius source.radius : ℝ)) :
    Navier.Endpoint.distance (EpisodeEndpoint.field stage.ring edge.next.physical.state)
      (stage.ring.endpoint edge.duration initial) ≤ (PolygonMeaning.amountRadius edge.next.radius : ℝ) := by
  let execution : Execution source edge.next := .canceled stage (.accepted edge (.nil edge.next))
  have bound := execution.error stage.ring stage.ring_matches initial compatible
  simpa only [execution, Execution.elapsed, add_zero] using bound

theorem exhausted_attempts_exclude_nonempty_execution {source target : EpisodeDelayOwner}
    (execution : Execution source target) (exhausted : source.physical.budget.attempts.val = 0)
    (nonempty : 0 < execution.length) : False := by
  have bounded := execution.attempt_bound
  omega

theorem exhausted_accepted_credits_exclude_accepted_steps {source target : EpisodeDelayOwner}
    (execution : Execution source target) (exhausted : source.physical.budget.accepted.val = 0)
    (accepted : 0 < execution.acceptedCount) : False := by
  have bounded := execution.accepted_bound
  omega

theorem canceled_only_excludes_accepted_cut {source target middle : EpisodeDelayOwner}
    (execution : Execution source target) (none : execution.acceptedCount = 0)
    (edge : AcceptedEdge middle) (cut : AcceptedCut execution middle edge) : False := by
  have present := cut.accepted_present
  omega

end Navier.Verification.GuardedExecutionRegressions

/-- info: 'Navier.Verification.GuardedExecutionRegressions.prospective_candidate_cannot_be_installed_by_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.prospective_candidate_cannot_be_installed_by_cancellation

/-- info: 'Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_advance_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_advance_radius

/-- info: 'Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_advance_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_advance_elapsed

/-- info: 'Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_refund_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_refund_attempt

/-- info: 'Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_spend_accepted_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.cancellation_cannot_spend_accepted_credit

/-- info: 'Navier.Verification.GuardedExecutionRegressions.wrong_restored_owner_excludes_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.wrong_restored_owner_excludes_handoff

/-- info: 'Navier.Verification.GuardedExecutionRegressions.canceled_only_has_zero_trace_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.canceled_only_has_zero_trace_increment

/-- info: 'Navier.Verification.GuardedExecutionRegressions.accepted_after_cancellation_keeps_original_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.accepted_after_cancellation_keeps_original_family

/-- info: 'Navier.Verification.GuardedExecutionRegressions.exhausted_attempts_exclude_nonempty_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.exhausted_attempts_exclude_nonempty_execution

/-- info: 'Navier.Verification.GuardedExecutionRegressions.exhausted_accepted_credits_exclude_accepted_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.exhausted_accepted_credits_exclude_accepted_steps

/-- info: 'Navier.Verification.GuardedExecutionRegressions.canceled_only_excludes_accepted_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedExecutionRegressions.canceled_only_excludes_accepted_cut
