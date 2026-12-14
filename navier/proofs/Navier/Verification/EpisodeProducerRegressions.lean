import Navier.Verification.EpisodeProducer

/-! Regressions preserve capture boundaries, reserved commits and spent cancellation work. -/

namespace Navier.Verification.EpisodeProducerRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.Verification.EpisodeProducer

theorem cells65_not_returned (cut : EpisodeCut) (snapshot : EpisodeSnapshot) :
    EpisodeCut.capture { cut with origin := { cut.origin with cells := 65#usize } } ≠ ok snapshot := by
  intro actual
  obtain ⟨bounded, _, _⟩ := capture_returned _ _ actual
  scalar_tac

theorem short_vector_not_returned (cut : EpisodeCut) (snapshot : EpisodeSnapshot)
    (short : cut.state.dissolved.val.length < cut.origin.cells.val) :
    EpisodeCut.capture cut ≠ ok snapshot := by
  intro actual
  obtain ⟨_, shape, _⟩ := capture_returned _ _ actual
  omega

/-- An empty vector with a zero-cell origin really returns a captured cut. -/
theorem zero_cell_empty_capture_admitted (cut : EpisodeCut) :
    let empty : EpisodeCut := { cut with
      origin := { cut.origin with cells := 0#usize },
      state := { cut.state with dissolved := ⟨[], by simp⟩ } }
    ∃ snapshot, EpisodeCut.capture empty = ok snapshot ∧ Captured empty snapshot := by
  dsimp only
  exact WP.spec_imp_exists (capture_spec _ (by scalar_tac) (by scalar_tac))

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem zero_allowance_not_produced (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (empty : staged.prepared.prepared.remaining = 0#u64) :
    EpisodeDelayOwner.stage owner target limit rhs endpoint ≠ ok (.Ok staged, back, afterRhs, afterEndpoint) := by
  intro actual
  obtain ⟨_, _, positive, _⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  rw [empty] at positive
  scalar_tac

theorem changed_snapshot_ordinal_not_produced (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (changed : staged.next.ordinal ≠ staged.snapshot.ordinal) :
    EpisodeDelayOwner.stage owner target limit rhs endpoint ≠ ok (.Ok staged, back, afterRhs, afterEndpoint) := by
  intro actual
  obtain ⟨_, _, _, coherent, _⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  exact changed coherent.ordinal

theorem cancellation_does_not_refund_attempt (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint = ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    back (.Err .Ordinal) ≠ owner := by
  obtain ⟨work, paid, _, _, _, _, _, _, _, _, _, backward⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  rw [backward]
  intro same
  have attempts := congrArg (fun returned : EpisodeDelayOwner => returned.physical.budget.attempts) same
  simp only [restoreEpisode] at attempts
  rw [attempts] at paid
  omega

/-- Replacement owned evidence cannot overwrite the producer's borrowed owner fields. -/
theorem replacement_evidence_does_not_change_returned_owner (owner : EpisodeDelayOwner)
    (target : F64) (limit : EndpointLimit) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (staged supplied : StagedEpisodeDelay)
    (back : StageReturned → EpisodeDelayOwner) (candidate : State)
    (assessment : reference.transport.periodic.audit.endpoint.EndpointReport)
    (next : NextDelayLedger) (source snapshot : EpisodeSnapshot)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint = ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    back (.Ok {
      supplied with
      prepared := {
        supplied.prepared with
        assessment,
        prepared := { supplied.prepared.prepared with candidate }
      }, next, source, snapshot
    }) =
      back (.Ok supplied) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, backward⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  rw [backward]
  rfl

/-- Installation consumes the checked reservation while preserving its stored successor. -/
theorem installed_ordinal_consumes_reservation (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner) (remaining : Std.U64)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint = ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    (back (.Ok (Navier.SourceProofs.Arithmetic.GuardedInterval.committedStaged staged remaining))).ordinal =
      { owner.ordinal with current := owner.ordinal.next } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, backward⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨run⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  rw [backward]
  simp only [restoreEpisode, Navier.SourceProofs.Arithmetic.GuardedInterval.committedStaged,
    run.next_ordinal]

end Navier.Verification.EpisodeProducerRegressions

/-- info: 'Navier.Verification.EpisodeProducerRegressions.cells65_not_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.cells65_not_returned

/-- info: 'Navier.Verification.EpisodeProducerRegressions.short_vector_not_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.short_vector_not_returned

/-- info: 'Navier.Verification.EpisodeProducerRegressions.zero_cell_empty_capture_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.zero_cell_empty_capture_admitted

/-- info: 'Navier.Verification.EpisodeProducerRegressions.zero_allowance_not_produced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.zero_allowance_not_produced

/-- info: 'Navier.Verification.EpisodeProducerRegressions.changed_snapshot_ordinal_not_produced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.changed_snapshot_ordinal_not_produced

/-- info: 'Navier.Verification.EpisodeProducerRegressions.cancellation_does_not_refund_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.cancellation_does_not_refund_attempt

/-- info: 'Navier.Verification.EpisodeProducerRegressions.replacement_evidence_does_not_change_returned_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.replacement_evidence_does_not_change_returned_owner

/-- info: 'Navier.Verification.EpisodeProducerRegressions.installed_ordinal_consumes_reservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducerRegressions.installed_ordinal_consumes_reservation
