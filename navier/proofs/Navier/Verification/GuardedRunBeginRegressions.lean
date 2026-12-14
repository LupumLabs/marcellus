import Navier.Verification.GuardedRunBegin
import Navier.Verification.GuardedRunExecution.PublicRegressions

/-! Edge cases at the actual begin boundary, retaining the post-begin issued
convention and distinguishing call fuel from numerical attempt work. -/
namespace Navier.Verification.GuardedRunBeginRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.GuardedRunBegin
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem zero_fuel_precedes_ordinal (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (empty : fuel.remaining = 0#usize)
    (_overflow : U64.checked_add owner.episode.ordinal 1#u64 = none) :
    GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Err ⟨fuel, .FuelExhausted⟩, fun _ => owner, rhs, endpoint) :=
  begin_zero_fuel owner target limit fuel rhs endpoint empty

theorem ordinal_refusal_charges_only_begin (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (nonempty : fuel.remaining ≠ 0#usize)
    (overflow : U64.checked_add owner.episode.ordinal 1#u64 = none) :
    ∃ issued, issued.remaining.val + 1 = fuel.remaining.val ∧
      GuardedRun.begin owner target limit fuel rhs endpoint =
        ok (.Err ⟨issued, .Episode .Ordinal⟩, fun _ => owner, rhs, endpoint) := by
  obtain ⟨issued, _, paid, actual⟩ := begin_ordinal_refusal owner target limit fuel rhs endpoint nonempty overflow
  exact ⟨issued, paid, actual⟩

omit [NavierSource.PublicOperations] in
theorem projection_requires_first_marking (owner : ReferenceEpisode) (projection : Projection owner) :
    0 < projection.markings.val.length := by
  have called := projection.marking_call
  by_contra outside
  simp [Slice.index_usize, outside] at called

omit [NavierSource.PublicOperations] in
theorem empty_gate_marking_excludes_projection (owner : ReferenceEpisode)
    (empty : owner.simulation.gate.state.marking.val = []) : ¬ Nonempty (Projection owner) := by
  rintro ⟨projection⟩
  have called := projection.markings_call
  rw [marking_projection] at called
  have same := Result.ok.inj called
  have positive := projection_requires_first_marking owner projection
  rw [← same] at positive
  simp [alloc.vec.Vec.deref, empty] at positive

section Success

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
variable (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
include success

theorem success_copies_manifest_request_and_phase :
    run.pending.manifest = owner.manifest ∧ run.pending.request = ⟨target, limit⟩ ∧
      run.pending.phase = .NeedsAnalysis := by
  rw [success.pending_custody]
  exact ⟨rfl, rfl, rfl⟩

theorem success_starts_both_histories :
    History success.staged owner.manifest ⟨target, limit⟩ run.pending ∧
      ChargedHistory success.staged owner.manifest ⟨target, limit⟩ success.issued
        run.pending run.fuel {} :=
  ⟨success.initial_history, success.initial_charged_history⟩

theorem one_credit_begin_leaves_zero (single : fuel.remaining = 1#usize) :
    run.fuel.remaining = 0#usize := by
  have paid := success.begin_debit
  scalar_tac

theorem one_credit_begin_cannot_dispatch (single : fuel.remaining = 1#usize) (after : Fuel) :
    Fuel.charge run.fuel ≠ ok (true, after) :=
  no_dispatch_after_exhaustion run.fuel after (one_credit_begin_leaves_zero success single)

theorem one_credit_begin_stops_before_first_helper (single : fuel.remaining = 1#usize)
    (instructions : Slice GuardedRunInstruction) (polygon : PolygonBudget)
    (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (bounded : instructions.val.length ≤ 256) (active : 0 < instructions.val.length) :
    ∃ runBack,
      GuardedRun.run run instructions polygon capture guards =
        ok (.Pending run (.FuelExhausted 0#usize), runBack, polygon, capture, guards) ∧
      back (.Ok (runBack (.Pending run (.FuelExhausted 0#usize)))) = retainAttempts owner success.work := by
  obtain ⟨runBack, actual, restored⟩ := Navier.Verification.GuardedRunExecution.run_zero_fuel run
    instructions polygon capture guards bounded active (one_credit_begin_leaves_zero success single)
  exact ⟨runBack, actual, by rw [restored]; exact success.custody⟩

theorem cancellation_keeps_begin_charge (returned : Fuel) (restored : GuardedRun)
    (canceled : GuardedRun.cancel run = ok (returned, restored)) :
    returned.remaining.val + 1 = fuel.remaining.val ∧
      back (.Ok restored) = retainAttempts owner success.work :=
  success.cancel returned restored canceled

theorem manifest_bound_is_not_inferred_from_begin (oversized : 64 < owner.manifest.count.val) :
    ¬ Invariant success.staged owner.manifest ⟨target, limit⟩ run.pending := by
  intro valid
  have bounded := valid.bounded
  omega

end Success

section Refusal

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {refusal : GuardedBeginRefusal} {back : BeginReturned → GuardedEpisode}
variable (refused : Refused owner target limit fuel rhs afterRhs endpoint afterEndpoint refusal back)
include refused

theorem free_stage_refusal_still_charges_begin (free : refused.debit = 0) :
    refusal.fuel.remaining.val + 1 = fuel.remaining.val ∧
      ∀ argument, back argument = owner := by
  have paid := refused.attempt_paid
  simp only [free, Nat.add_zero] at paid
  have same : refused.work = owner.episode.simulation.budget.attempts := by scalar_tac
  refine ⟨refused.begin_debit, ?_⟩
  intro argument
  rw [refused.custody, same]
  rfl

theorem charged_stage_refusal_keeps_both_debits (charged : refused.debit = 1)
    (argument : BeginReturned) :
    refusal.fuel.remaining.val + 1 = fuel.remaining.val ∧
      (back argument).episode.simulation.budget.attempts.val + 1 =
        owner.episode.simulation.budget.attempts.val := by
  refine ⟨refused.begin_debit, ?_⟩
  rw [refused.custody]
  simpa only [retainAttempts, charged] using refused.attempt_paid

theorem supplied_success_cannot_install_after_refusal (supplied : GuardedRun) :
    (back (.Ok supplied)).episode.simulation.state = owner.episode.simulation.state ∧
      (back (.Ok supplied)).episode.simulation.budget.accepted = owner.episode.simulation.budget.accepted :=
  ⟨refused.state_retained _, refused.accepted_retained _⟩

end Refusal

end Navier.Verification.GuardedRunBeginRegressions
