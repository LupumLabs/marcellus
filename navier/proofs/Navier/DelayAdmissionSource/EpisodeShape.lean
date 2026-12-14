import Navier.DelayAdmissionSource.Shape
import Navier.Verification.EpisodeProducer

/-! Exact candidate shape through the actual audited delay and episode owners. -/

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open NavierEpisodeProducerSource.hybrid
open NavierEpisodeProducerSource.hybrid.endpoint
open NavierEpisodeProducerSource.hybrid.reference_episode
open Navier.Verification.EpisodeProducer
open NavierEpisodeProducerSource.reference.transport.periodic.audit.affine.time.endpoint
open NavierEpisodeProducerSource.reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.EpisodeAdmissionShape

variable [NavierSource.PublicTypes] [NavierStateAdmissionSource.MeasuredOperations]
variable [NavierDelayAdmissionSource.ProposalOperations]

/-- Keep duration conversion while replacing the builder slot with its translated body. -/
@[reducible]
def checkedOperations (base : NavierSource.PublicOperations) : NavierSource.PublicOperations :=
  { base with build := NavierDelayAdmissionSource.hybrid.delay.DelayBuilder.build }

theorem checked_duration (base : NavierSource.PublicOperations) :
    (checkedOperations base).duration = base.duration := rfl

theorem checked_build (base : NavierSource.PublicOperations) :
    (checkedOperations base).build =
      NavierDelayAdmissionSource.hybrid.delay.DelayBuilder.build := rfl

/-- Successful audited preparation checks exactly the candidate it retains. -/
theorem successful_audited_shape (base : NavierSource.PublicOperations)
    (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : AuditedReturned → AuditedDelayOwner)
    (actual : @AuditedDelayOwner.prepare_until_audited _ (checkedOperations base)
      owner target limit rhs endpoint = ok (.Ok pending, back, afterRhs, afterEndpoint)) :
    pending.prepared.candidate.dissolved.val.length = owner.model.cells.val := by
  letI : NavierSource.PublicOperations := checkedOperations base
  obtain ⟨_, _, _, _, _, _, span, _, _, _, built, _⟩ :=
    audited_success_custody owner target limit rhs afterRhs endpoint afterEndpoint pending back actual
  exact Navier.DelayAdmissionShape.successful_build_shape
    ⟨owner.model, owner.initial_inventory, owner.tolerance, span⟩ owner.state
    pending.prepared.candidate pending.prepared.acceptance built

/-- Staging retains the actual admitted candidate, independently of prefix capture. -/
theorem successful_stage_shape (base : NavierSource.PublicOperations)
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : @EpisodeDelayOwner.stage _ (checkedOperations base) owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    staged.prepared.prepared.candidate.dissolved.val.length = owner.physical.model.cells.val := by
  letI : NavierSource.PublicOperations := checkedOperations base
  obtain ⟨run⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  exact successful_audited_shape base owner.physical target limit rhs afterRhs endpoint afterEndpoint
    staged.prepared run.prepareBack run.preparation_call

omit [NavierSource.PublicTypes] [NavierStateAdmissionSource.MeasuredOperations]
    [NavierDelayAdmissionSource.ProposalOperations] in
/-- Successful actual commit moves the retained candidate into the resumed state slot. -/
theorem successful_staged_commit_state (staged committed : StagedEpisodeDelay)
    (receipt : EpisodeDelay) (actual : StagedEpisodeDelay.commit staged = ok (receipt, committed)) :
    committed.prepared.prepared.state = staged.prepared.prepared.candidate := by
  cases subtracted : staged.prepared.prepared.remaining - 1#u64 with
  | fail error =>
    simp! [StagedEpisodeDelay.commit, PreparedAuditedDelay.commit, PreparedDelay.commit,
      subtracted] at actual
  | div =>
    simp! [StagedEpisodeDelay.commit, PreparedAuditedDelay.commit, PreparedDelay.commit,
      subtracted] at actual
  | ok remaining =>
    simp! [StagedEpisodeDelay.commit, PreparedAuditedDelay.commit, PreparedDelay.commit,
      subtracted] at actual
    obtain ⟨rfl, rfl⟩ := actual
    rfl

/-- Actual staging, commit and backward resumption preserve model and exact field shape. -/
theorem successful_commit_shape (base : NavierSource.PublicOperations)
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged committed : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (receipt : EpisodeDelay)
    (produced : @EpisodeDelayOwner.stage _ (checkedOperations base) owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint))
    (installed : StagedEpisodeDelay.commit staged = ok (receipt, committed)) :
    (back (.Ok committed)).physical.model = owner.physical.model ∧
      (back (.Ok committed)).physical.state = staged.prepared.prepared.candidate ∧
      (back (.Ok committed)).physical.state.dissolved.val.length =
        (back (.Ok committed)).physical.model.cells.val := by
  letI : NavierSource.PublicOperations := checkedOperations base
  have shape := successful_stage_shape base owner target limit rhs afterRhs endpoint afterEndpoint
    staged back produced
  have state := successful_staged_commit_state staged committed receipt installed
  obtain ⟨work, _, _, _, _, _, _, _, _, _, _, backward⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back produced
  rw [backward]
  exact ⟨rfl, state, by simpa only [restoreEpisode, state] using shape⟩

/-- Cancellation preserves the already admitted field and model, while retaining spent work. -/
theorem cancellation_preserves_shape (base : NavierSource.PublicOperations)
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : @EpisodeDelayOwner.stage _ (checkedOperations base) owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint))
    (shape : owner.physical.state.dissolved.val.length = owner.physical.model.cells.val) :
    (back (.Ok staged)).physical.model = owner.physical.model ∧
      (back (.Ok staged)).physical.state = owner.physical.state ∧
      (back (.Ok staged)).physical.state.dissolved.val.length =
        (back (.Ok staged)).physical.model.cells.val := by
  letI : NavierSource.PublicOperations := checkedOperations base
  obtain ⟨work, _, _, _, state, _, _, _, _, _, _, backward⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  rw [backward]
  exact ⟨rfl, state, by simpa only [restoreEpisode, state] using shape⟩

end Navier.EpisodeAdmissionShape

/-- info: 'Navier.EpisodeAdmissionShape.checked_duration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.EpisodeAdmissionShape.checked_duration
/-- info: 'Navier.EpisodeAdmissionShape.checked_build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.EpisodeAdmissionShape.checked_build
/-- info: 'Navier.EpisodeAdmissionShape.successful_audited_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.EpisodeAdmissionShape.successful_audited_shape
/-- info: 'Navier.EpisodeAdmissionShape.successful_stage_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.EpisodeAdmissionShape.successful_stage_shape
/-- info: 'Navier.EpisodeAdmissionShape.successful_staged_commit_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.EpisodeAdmissionShape.successful_staged_commit_state
/-- info: 'Navier.EpisodeAdmissionShape.successful_commit_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.EpisodeAdmissionShape.successful_commit_shape
/-- info: 'Navier.EpisodeAdmissionShape.cancellation_preserves_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.EpisodeAdmissionShape.cancellation_preserves_shape
