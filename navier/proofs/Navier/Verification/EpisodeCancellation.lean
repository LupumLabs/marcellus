import Navier.Verification.EpisodeEndpoint
import Navier.Endpoint.Trace

/-! Returning the original successful stage through its actual backward function
restores the incoming field and ledger while retaining one spent attempt.
This is custody of the emitted backward call, not a forward refusal or native Drop law.
-/

namespace Navier.Verification.EpisodeCancellation

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.Verification.EpisodeProducer
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

noncomputable section

/-- A successful stage whose originally issued value is returned without commit. -/
structure CanceledStage (owner : EpisodeDelayOwner) where
  target : F64
  limit : EndpointLimit
  rhs : reference.rhs.AuditBudget
  afterRhs : reference.rhs.AuditBudget
  endpoint : EndpointBudget
  afterEndpoint : EndpointBudget
  staged : StagedEpisodeDelay
  back : StageReturned → EpisodeDelayOwner
  produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
    ok (.Ok staged, back, afterRhs, afterEndpoint)

def CanceledStage.next {owner : EpisodeDelayOwner} (stage : CanceledStage owner) : EpisodeDelayOwner :=
  stage.back (.Ok stage.staged)

/-- The complete owner frame follows from the actual original-stage backward transport. -/
theorem CanceledStage.restored {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    ∃ work : Std.U64, work.val + 1 = owner.physical.budget.attempts.val ∧
      stage.next = { owner with
        physical := { owner.physical with budget := { owner.physical.budget with attempts := work } } } := by
  obtain ⟨work, paid, _, restored⟩ := producer_backward_transport owner stage.target stage.limit stage.rhs
    stage.afterRhs stage.endpoint stage.afterEndpoint stage.staged stage.back stage.produced
  refine ⟨work, paid, ?_⟩
  change stage.back (.Ok stage.staged) = _
  rw [restored]
  rfl

theorem CanceledStage.state_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.physical.state = owner.physical.state := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.model_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.physical.model = owner.physical.model := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.radius_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.radius = owner.radius := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.elapsed_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.elapsed = owner.elapsed := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.ordinal_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.ordinal = owner.ordinal := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.packet_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.packet = owner.packet := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.actions_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.actions = owner.actions := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.marking_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.marking = owner.marking := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.accepted_retained {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.physical.budget.accepted = owner.physical.budget.accepted := by
  obtain ⟨_, _, restored⟩ := stage.restored
  rw [restored]

theorem CanceledStage.attempt_paid {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    stage.next.physical.budget.attempts.val + 1 = owner.physical.budget.attempts.val := by
  obtain ⟨work, paid, restored⟩ := stage.restored
  rw [restored]
  exact paid

/-- Admission comes from the actual successful assessment, without a limit origin or error premise. -/
theorem CanceledStage.operator_admitted {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    Navier.Endpoint.Operator.Admitted owner.physical.model := by
  obtain ⟨_, duration, _, _, _, assessed⟩ := EpisodeEndpoint.produced_assessment owner stage.target stage.limit
    stage.rhs stage.afterRhs stage.endpoint stage.afterEndpoint stage.staged stage.back stage.produced
  obtain ⟨acquired⟩ := EndpointAcquisition.returned owner.physical.model
    (alloc.vec.Vec.deref owner.physical.state.dissolved)
    (alloc.vec.Vec.deref stage.staged.prepared.prepared.candidate.dissolved)
    duration stage.limit stage.rhs stage.afterRhs stage.endpoint stage.afterEndpoint
    stage.staged.prepared.assessment assessed
  have source_length : acquired.model.source.val.length = owner.physical.model.cells.val := by
    have words := congrArg (fun values : Slice Std.U64 => values.val.length) acquired.source_bits
    have copied : acquired.model.source.val.length =
        (alloc.vec.Vec.deref owner.physical.state.dissolved).val.length := by
      simpa only [PeriodicCapture.bits, Adapter.words, List.length_map] using words
    exact copied.trans acquired.source_length
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← source_length]; exact acquired.valid.minimum
  · rw [← source_length]; exact acquired.valid.maximum
  · rw [← acquired.right_bits]; exact acquired.valid.right_nonnegative
  · rw [← acquired.left_bits]; exact acquired.valid.left_nonnegative

def CanceledStage.ring {owner : EpisodeDelayOwner} (stage : CanceledStage owner) : Navier.Endpoint.Ring :=
  stage.operator_admitted.ring

theorem CanceledStage.ring_matches {owner : EpisodeDelayOwner} (stage : CanceledStage owner) :
    Navier.Endpoint.Operator.Matches owner.physical.model stage.ring :=
  stage.operator_admitted.matches

theorem CanceledStage.next_matches {owner : EpisodeDelayOwner} (stage : CanceledStage owner)
    (ring : Navier.Endpoint.Ring) (matched : Navier.Endpoint.Operator.Matches owner.physical.model ring) :
    Navier.Endpoint.Operator.Matches stage.next.physical.model ring := by
  rw [stage.model_retained]
  exact matched

/-- Uncommitted restoration has zero reference duration and zero local numerical charge. -/
def CanceledStage.toStep {owner : EpisodeDelayOwner} (stage : CanceledStage owner)
    (ring : Navier.Endpoint.Ring) :
    Navier.Endpoint.Step (EpisodeEndpoint.field ring owner.physical.state)
      (EpisodeEndpoint.field ring stage.next.physical.state) :=
  ⟨0, 0, by simp [stage.state_retained, ring.endpoint_zero, Navier.Endpoint.distance]⟩

end
end Navier.Verification.EpisodeCancellation

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.next

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.restored

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.state_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.state_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.model_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.model_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.radius_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.radius_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.elapsed_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.elapsed_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.ordinal_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.ordinal_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.packet_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.packet_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.actions_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.actions_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.marking_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.marking_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.accepted_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.accepted_retained

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.attempt_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.attempt_paid

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.operator_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.operator_admitted

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.ring

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.ring_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.ring_matches

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.next_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.next_matches

/-- info: 'Navier.Verification.EpisodeCancellation.CanceledStage.toStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeCancellation.CanceledStage.toStep
