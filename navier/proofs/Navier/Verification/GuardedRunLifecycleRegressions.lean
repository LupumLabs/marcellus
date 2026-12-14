import Navier.Verification.GuardedRunLifecycle

/-! Observable public-owner changes and resource custody at actual lifecycle calls. -/
namespace Navier.Verification.GuardedRunLifecycleRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedRunBegin
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.GuardedRunExecution
open Navier.Verification.GuardedRunExecution.LoanTransport
open Navier.Verification.GuardedRunLifecycle

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

section Success

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
variable (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
include success

/-- Each changed loan reaches its public field; the preparation attempt stays spent. -/
theorem changed_loans_reach_public_owner (value : Retained) :
    let restored := back (.Ok (putRun run value))
    (restored.episode.simulation.state, restored.episode.simulation.budget.accepted,
      restored.episode.radius, restored.episode.elapsed, restored.episode.ordinal,
      restored.episode.packet) = value ∧
      restored.episode.simulation.budget.attempts = success.work := by
  dsimp only
  rw [owner_transport success value]
  cases value with | mk state rest => cases rest with | mk remaining rest =>
    cases rest with | mk radius rest => cases rest with | mk elapsed rest =>
      cases rest; exact ⟨rfl, rfl⟩

theorem changed_loans_preserve_public_context (value : Retained) :
    let restored := back (.Ok (putRun run value))
    restored.manifest = owner.manifest ∧ restored.episode.origin = owner.episode.origin ∧
      restored.episode.motion = owner.episode.motion ∧
      restored.episode.simulation.model = owner.episode.simulation.model ∧
      restored.episode.simulation.gate = owner.episode.simulation.gate ∧
      restored.episode.simulation.initial_inventory = owner.episode.simulation.initial_inventory ∧
      restored.episode.simulation.tolerance = owner.episode.simulation.tolerance := by
  dsimp only
  rw [owner_transport success value]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A batch can contain any admitted finite prefix before its actual Ready. -/
theorem actual_ready_needs_no_assumed_commit_or_callback
    (bounded : owner.manifest.count.val ≤ 64) (instructions : Slice GuardedRunInstruction)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (prepared : PreparedGuardedDelay) (remainingFuel : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun) (count_bounded : instructions.val.length ≤ 256)
    (inputs : SliceFuelReachableInputs instructions run.fuel)
    (actual : GuardedRun.run run instructions polygon capture guards =
      ok (.Ready prepared remainingFuel, runBack, afterPolygon, afterCapture, afterGuards)) :
    Nonempty (Completion success prepared remainingFuel runBack
      ⟨polygon, capture, guards⟩ ⟨afterPolygon, afterCapture, afterGuards⟩) :=
  ready_completion success bounded instructions polygon afterPolygon capture afterCapture guards
    afterGuards prepared remainingFuel runBack count_bounded inputs actual

section Completed

variable {prepared : PreparedGuardedDelay} {remainingFuel : Fuel}
variable {runBack : GuardedRunOutcome → GuardedRun} {initial final : Budgets}
variable (completion : Completion success prepared remainingFuel runBack initial final)
include completion

theorem commit_installs_candidate_and_all_ledgers :
    let restored := back (.Ok (runBack (.Ready
      (GuardedInterval.committedPrepared prepared completion.remaining) remainingFuel)))
    restored.episode.simulation.state = success.staged.prepared.prepared.candidate ∧
      restored.episode.simulation.budget = success.staged.snapshot.delays ∧
      restored.episode.radius = success.staged.snapshot.radius ∧
      restored.episode.elapsed = success.staged.snapshot.elapsed ∧
      restored.episode.ordinal = success.staged.snapshot.ordinal ∧
      restored.episode.packet = success.staged.snapshot.status := by
  dsimp only
  rw [completion.restored]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem commit_keeps_manifest_gate_and_operator :
    let restored := back (.Ok (runBack (.Ready
      (GuardedInterval.committedPrepared prepared completion.remaining) remainingFuel)))
    restored.manifest = owner.manifest ∧
      restored.episode.simulation.gate = owner.episode.simulation.gate ∧
      restored.episode.simulation.model = owner.episode.simulation.model ∧
      restored.episode.origin = owner.episode.origin ∧ restored.episode.motion = owner.episode.motion := by
  dsimp only
  rw [completion.restored]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem commit_receipt_keeps_interval_and_original_source :
    (GuardedInterval.committedReceipt prepared).interval = prepared.interval ∧
      (GuardedInterval.committedReceipt prepared).interval.source = success.staged.source ∧
      (GuardedInterval.committedReceipt prepared).delay.snapshot = success.staged.snapshot := by
  refine ⟨rfl, completion.ready.source_retained, ?_⟩
  change prepared.staged.snapshot = success.staged.snapshot
  rw [completion.ready.staged_retained]

theorem commit_keeps_all_three_distinct_resource_debits :
    remainingFuel.remaining.val + 1 + completion.totals.calls = fuel.remaining.val ∧
      success.staged.snapshot.delays.attempts.val + 1 = owner.episode.simulation.budget.attempts.val ∧
      completion.remaining.val + 1 = owner.episode.simulation.budget.accepted.val :=
  ⟨completion.fuel_paid, completion.attempt_paid, completion.accepted_paid⟩

theorem commit_keeps_reached_budget_balances :
    final.polygon.remaining.val + completion.totals.polygon = initial.polygon.remaining.val ∧
      final.capture.remaining.val + completion.totals.capture = initial.capture.remaining.val ∧
      final.guards.remaining.val + completion.totals.guards = initial.guards.remaining.val := by
  have work := completion.work_balance
  exact ⟨work.polygon, work.capture, work.guards⟩

end Completed

/-- Cancellation after an actual Pending batch restores the source and keeps all call debits. -/
theorem pending_batch_cancellation_keeps_source_and_fuel
    (bounded : owner.manifest.count.val ≤ 64) (instructions : Slice GuardedRunInstruction)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (retained restored : GuardedRun) (stop : GuardedRunStop)
    (runBack : GuardedRunOutcome → GuardedRun) (returnedFuel : Fuel)
    (count_bounded : instructions.val.length ≤ 256)
    (inputs : SliceFuelReachableInputs instructions run.fuel)
    (actual : GuardedRun.run run instructions polygon capture guards =
      ok (.Pending retained stop, runBack, afterPolygon, afterCapture, afterGuards))
    (canceled : GuardedRun.cancel retained = ok (returnedFuel, restored)) :
    ∃ totals, Accounting success.issued returnedFuel totals owner.manifest ∧
      returnedFuel.remaining.val + 1 + totals.calls = fuel.remaining.val ∧
      back (.Ok (runBack (.Pending restored stop))) = retainAttempts owner success.work := by
  obtain ⟨bundle, called, post, _⟩ := success.run_total bounded instructions polygon capture guards count_bounded inputs
  have same := Result.ok.inj (called.symm.trans actual)
  subst bundle
  obtain ⟨totals, _, counted, _, _, custody⟩ := post
  obtain ⟨sameFuel, sameRun⟩ := Navier.Verification.GuardedRun.cancel_custody retained restored returnedFuel canceled
  have paid := success.fuel_paid
  have accounted := counted.fuel
  change retained.fuel.remaining.val + totals.calls = success.issued.remaining.val at accounted
  refine ⟨totals, ?_, ?_, ?_⟩
  · simpa only [sameFuel, outcomeFuel] using counted
  · rw [sameFuel]; omega
  · rw [sameRun, custody]; exact success.custody

theorem refused_batch_cancellation_keeps_source_and_fuel
    (bounded : owner.manifest.count.val ≤ 64) (instructions : Slice GuardedRunInstruction)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (retained restored : GuardedRun) (error : GuardedRunError)
    (runBack : GuardedRunOutcome → GuardedRun) (returnedFuel : Fuel)
    (count_bounded : instructions.val.length ≤ 256)
    (inputs : SliceFuelReachableInputs instructions run.fuel)
    (actual : GuardedRun.run run instructions polygon capture guards =
      ok (.Refused retained error, runBack, afterPolygon, afterCapture, afterGuards))
    (canceled : GuardedRun.cancel retained = ok (returnedFuel, restored)) :
    ∃ totals, Accounting success.issued returnedFuel totals owner.manifest ∧
      returnedFuel.remaining.val + 1 + totals.calls = fuel.remaining.val ∧
      back (.Ok (runBack (.Refused restored error))) = retainAttempts owner success.work := by
  obtain ⟨bundle, called, post, _⟩ := success.run_total bounded instructions polygon capture guards count_bounded inputs
  have same := Result.ok.inj (called.symm.trans actual)
  subst bundle
  obtain ⟨totals, _, counted, _, _, custody⟩ := post
  obtain ⟨sameFuel, sameRun⟩ := Navier.Verification.GuardedRun.cancel_custody retained restored returnedFuel canceled
  have paid := success.fuel_paid
  have accounted := counted.fuel
  change retained.fuel.remaining.val + totals.calls = success.issued.remaining.val at accounted
  refine ⟨totals, ?_, ?_, ?_⟩
  · simpa only [sameFuel, outcomeFuel] using counted
  · rw [sameFuel]; omega
  · rw [sameRun, custody]; exact success.custody

end Success

/-- A fabricated successful payload cannot install through an actual refused begin. -/
theorem refused_begin_ignores_changed_success_payload
    {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
    {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
    {refusal : GuardedBeginRefusal} {back : BeginReturned → GuardedEpisode}
    (refused : Refused owner target limit fuel rhs afterRhs endpoint afterEndpoint refusal back)
    (supplied : GuardedRun) (value : Retained) :
    back (.Ok (putRun supplied value)) = retainAttempts owner refused.work :=
  refused.custody _

end Navier.Verification.GuardedRunLifecycleRegressions
