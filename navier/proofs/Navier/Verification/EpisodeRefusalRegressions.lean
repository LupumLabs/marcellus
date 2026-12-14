import Navier.Verification.EpisodeRefusal

/-! Refusal controls retain actual stage equations and exclude owner substitution.
Free calls have no attempt debit; charged calls retain their spent attempt.
-/

namespace Navier.Verification.EpisodeRefusalRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode
open Navier.Verification.EpisodeProducer
open Navier.Verification.EpisodeRefusal

set_option autoImplicit false

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem free_refusal_retains_whole_owner {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (free : stage.charge = 0) (argument : StageReturned) : stage.back argument = owner := by
  rw [stage.constant_back, stage.free_restores_owner free]

theorem charged_refusal_cannot_refund {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (charged : stage.charge = 1) (argument : StageReturned) :
    (stage.back argument).physical.budget.attempts.val < owner.physical.budget.attempts.val := by
  rw [stage.constant_back]
  have paid := stage.charged_attempt_paid charged
  omega

theorem arbitrary_backward_argument_cannot_install {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) : (stage.back argument).physical.state = owner.physical.state := by
  rw [stage.constant_back, stage.state_retained]

theorem prospective_candidate_cannot_be_installed {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (supplied : StagedEpisodeDelay) (changed : supplied.prepared.prepared.candidate ≠ owner.physical.state) :
    (stage.back (.Ok supplied)).physical.state ≠ supplied.prepared.prepared.candidate := by
  rw [arbitrary_backward_argument_cannot_install]
  exact Ne.symm changed

theorem refusal_cannot_change_radius {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) (changed : reference.history.AmountRadius) (different : changed ≠ owner.radius) :
    (stage.back argument).radius ≠ changed := by
  rw [stage.constant_back, stage.radius_retained]
  exact Ne.symm different

theorem refusal_cannot_change_elapsed {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) (changed : reference.history.ElapsedTime) (different : changed ≠ owner.elapsed) :
    (stage.back argument).elapsed ≠ changed := by
  rw [stage.constant_back, stage.elapsed_retained]
  exact Ne.symm different

theorem refusal_cannot_change_whole_ordinal {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) (changed : StageOrdinal) (different : changed ≠ owner.ordinal) :
    (stage.back argument).ordinal ≠ changed := by
  rw [stage.constant_back, stage.ordinal_retained]
  exact Ne.symm different

theorem refusal_cannot_change_packet {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) (changed : EpisodePacketStatus) (different : changed ≠ owner.packet) :
    (stage.back argument).packet ≠ changed := by
  rw [stage.constant_back, stage.packet_retained]
  exact Ne.symm different

theorem refusal_cannot_spend_accepted_credit {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) :
    ¬(stage.back argument).physical.budget.accepted.val < owner.physical.budget.accepted.val := by
  rw [stage.constant_back, stage.accepted_retained]
  exact lt_irrefl _

theorem refusal_cannot_change_accepted_credit {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) (changed : Std.U64) (different : changed ≠ owner.physical.budget.accepted) :
    (stage.back argument).physical.budget.accepted ≠ changed := by
  rw [stage.constant_back, stage.accepted_retained]
  exact Ne.symm different

/-- Any mismatch with the exact emitted frame excludes the returned-owner handoff. -/
theorem wrong_returned_owner_excludes_handoff {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (wrong : EpisodeDelayOwner) (different : wrong ≠ { owner with physical := { owner.physical with
      budget := { owner.physical.budget with attempts := stage.next.physical.budget.attempts } } }) :
    wrong ≠ stage.next := by
  rw [stage.returned_frame]
  exact different

theorem charged_refusal_excludes_original_owner_handoff {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (charged : stage.charge = 1) : stage.next ≠ owner := by
  intro same
  have paid := stage.charged_attempt_paid charged
  rw [same] at paid
  omega

theorem zero_charge_calls_do_not_spend_attempts {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (free : stage.charge = 0) : stage.next.physical.budget.attempts = owner.physical.budget.attempts := by
  rw [stage.free_restores_owner free]

/-- A free refusal can be called again at the same restored owner with the same inputs. -/
theorem repeated_free_refusal_keeps_actual_equation {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (free : stage.charge = 0) : EpisodeDelayOwner.stage stage.next stage.target stage.limit stage.rhs stage.endpoint =
      ok (.Err stage.error, stage.back, stage.afterRhs, stage.afterEndpoint) := by
  rw [stage.free_restores_owner free]
  exact stage.produced

theorem exhausted_attempts_force_free_refusal {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (exhausted : owner.physical.budget.attempts.val = 0) : stage.charge = 0 ∧ stage.next = owner := by
  have paid := stage.attempt_account
  have free : stage.charge = 0 := by omega
  exact ⟨free, stage.free_restores_owner free⟩

end Navier.Verification.EpisodeRefusalRegressions

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.free_refusal_retains_whole_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.free_refusal_retains_whole_owner

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.charged_refusal_cannot_refund' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.charged_refusal_cannot_refund

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.arbitrary_backward_argument_cannot_install' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.arbitrary_backward_argument_cannot_install

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.prospective_candidate_cannot_be_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.prospective_candidate_cannot_be_installed

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_radius

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_elapsed

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_whole_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_whole_ordinal

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_packet

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_spend_accepted_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_spend_accepted_credit

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_accepted_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.refusal_cannot_change_accepted_credit

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.wrong_returned_owner_excludes_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.wrong_returned_owner_excludes_handoff

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.charged_refusal_excludes_original_owner_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.charged_refusal_excludes_original_owner_handoff

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.zero_charge_calls_do_not_spend_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.zero_charge_calls_do_not_spend_attempts

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.repeated_free_refusal_keeps_actual_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.repeated_free_refusal_keeps_actual_equation

/-- info: 'Navier.Verification.EpisodeRefusalRegressions.exhausted_attempts_force_free_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusalRegressions.exhausted_attempts_force_free_refusal
