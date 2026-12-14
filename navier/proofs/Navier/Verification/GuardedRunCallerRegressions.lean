import Navier.Verification.GuardedRunCaller
import Navier.GuardedRunCallerSource.ElaborationRegression

/-! Observable edge branches of the actual caller and its returned owner. -/
namespace Navier.Verification.GuardedRunCallerRegressions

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
open Navier.Verification.GuardedRunCaller
open public_session_tests

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
/-- The admitted boundary requires exactly the manifest and reachable numerical inputs. -/
theorem admission_boundary_256 (manifest : Manifest) (instructions : Slice GuardedRunInstruction)
    (fuel : Fuel) (full : instructions.val.length = 256) :
    PublicRunAdmission manifest instructions fuel ↔
      manifest.count.val ≤ 64 ∧ SliceFuelReachableInputs instructions fuel := by
  exact ⟨fun admitted => admitted (by omega), fun admitted _ => admitted⟩

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
/-- The first rejected size admits arbitrary manifests, slabs and fuel. -/
theorem admission_boundary_257 (manifest : Manifest) (instructions : Slice GuardedRunInstruction)
    (fuel : Fuel) (oversized : instructions.val.length = 257) :
    PublicRunAdmission manifest instructions fuel := by
  intro small
  omega

/-- No instruction or private-stage premise is needed after public fuel exhaustion. -/
theorem zero_fuel_skips_both_batches (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (budgets : Budgets)
    (empty : fuel.remaining = 0#usize) :
    first_session owner target limit fuel first second rhs endpoint budgets.polygon budgets.capture budgets.guards =
      ok ((.BeginRefused .FuelExhausted, fuel), owner, rhs, endpoint,
        budgets.polygon, budgets.capture, budgets.guards) := by
  exact (first_session_begin_refused owner target limit fuel first second rhs rhs endpoint endpoint budgets
    ⟨fuel, .FuelExhausted⟩ (fun _ => owner)
    (begin_zero_fuel owner target limit fuel rhs endpoint empty)).1

/-- An ordinal refusal preserves all three helper budgets and spends only begin fuel. -/
theorem ordinal_refusal_skips_both_batches (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (budgets : Budgets)
    (nonempty : fuel.remaining ≠ 0#usize)
    (overflow : U64.checked_add owner.episode.ordinal 1#u64 = none) :
    ∃ issued, issued.remaining.val + 1 = fuel.remaining.val ∧
      first_session owner target limit fuel first second rhs endpoint budgets.polygon budgets.capture budgets.guards =
        ok ((.BeginRefused (.Episode .Ordinal), issued), owner, rhs, endpoint,
          budgets.polygon, budgets.capture, budgets.guards) := by
  obtain ⟨issued, _, paid, begun⟩ := begin_ordinal_refusal owner target limit fuel rhs endpoint nonempty overflow
  exact ⟨issued, paid, (first_session_begin_refused owner target limit fuel first second rhs rhs
    endpoint endpoint budgets ⟨issued, .Episode .Ordinal⟩ (fun _ => owner) begun).1⟩

/-- A returned begin refusal completes the caller before either batch needs admission. -/
theorem begin_refusal_completes_without_admission (owner : GuardedEpisode) (target : F64)
    (limit : EndpointLimit) (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (budgets : Budgets) (refusal : GuardedBeginRefusal) (back : BeginReturned → GuardedEpisode)
    (begun : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Err refusal, back, afterRhs, afterEndpoint)) :
    Nonempty (FirstEvidence owner target limit fuel first second rhs endpoint budgets
      ((.BeginRefused refusal.error, refusal.fuel), back (.Err refusal), afterRhs, afterEndpoint,
        budgets.polygon, budgets.capture, budgets.guards)) := by
  obtain ⟨returned, actual, evidence⟩ := first_session_complete owner target limit fuel first second
    rhs endpoint budgets ⟨.Err refusal, back, afterRhs, afterEndpoint, begun⟩
    (by intro run runBack returnedRhs returnedEndpoint actual; rw [begun] at actual; cases actual)
    (by intro run runBack returnedRhs returnedEndpoint retained stop firstBack polygon capture guards actual
        rw [begun] at actual
        cases actual)
  have refused := (first_session_begin_refused owner target limit fuel first second rhs afterRhs
    endpoint afterEndpoint budgets refusal back begun).1
  have same := Result.ok.inj (actual.symm.trans refused)
  subst returned
  exact evidence

section Successful

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
variable (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
include success

/-- Public size refusal precedes every run charge and skips the second batch. -/
theorem oversized_first_batch_refuses (first second : Slice GuardedRunInstruction) (budgets : Budgets)
    (oversized : 256 < first.val.length) :
    first_session owner target limit fuel first second rhs endpoint budgets.polygon budgets.capture budgets.guards =
      ok ((.Refused (.Size first.len), run.fuel), retainAttempts owner success.work,
        afterRhs, afterEndpoint, budgets.polygon, budgets.capture, budgets.guards) ∧
      run.fuel.remaining.val + 1 = fuel.remaining.val := by
  obtain ⟨runBack, called, custody⟩ := run_oversized run first budgets.polygon budgets.capture budgets.guards oversized
  have actual := first_refused owner target limit fuel first second rhs afterRhs endpoint afterEndpoint
    budgets.polygon budgets.polygon budgets.capture budgets.capture budgets.guards budgets.guards
    run back success.actual run (.Size first.len) runBack called
  rw [custody, copy_run_self, success.custody] at actual
  exact ⟨actual, success.begin_debit⟩

/-- The complete law needs no manifest or slab premises on either bypassed batch. -/
theorem oversized_first_batch_completes (first second : Slice GuardedRunInstruction) (budgets : Budgets)
    (oversized : 256 < first.val.length) :
    Nonempty (Navier.Verification.GuardedRunCaller.Completion success first second budgets) := by
  obtain ⟨runBack, called, _⟩ := run_oversized run first budgets.polygon budgets.capture budgets.guards oversized
  exact first_session_total success first second budgets (by intro small; omega)
    (by intro retained stop firstBack polygon capture guards actual
        rw [called] at actual
        cases actual)

/-- Even zero post-begin fuel cannot overtake the public size refusal. -/
theorem one_credit_oversized_first_is_size (first second : Slice GuardedRunInstruction) (budgets : Budgets)
    (single : fuel.remaining = 1#usize) (oversized : first.val.length = 257) :
    first_session owner target limit fuel first second rhs endpoint budgets.polygon budgets.capture budgets.guards =
      ok ((.Refused (.Size 257#usize), run.fuel), retainAttempts owner success.work,
        afterRhs, afterEndpoint, budgets.polygon, budgets.capture, budgets.guards) ∧
      run.fuel.remaining = 0#usize := by
  have count : first.len = 257#usize := by scalar_tac
  have actual := (oversized_first_batch_refuses success first second budgets (by omega)).1
  refine ⟨by simpa only [count] using actual, ?_⟩
  have paid := success.begin_debit
  scalar_tac

/-- A rejected second batch retains every charged call and work debit of the first. -/
theorem oversized_second_keeps_first_history (first second : Slice GuardedRunInstruction)
    (initial middle : Budgets) (retained : GuardedRun) (stop : GuardedRunStop)
    (firstBack : GuardedRunOutcome → GuardedRun)
    (firstAdmission : PublicRunAdmission owner.manifest first run.fuel)
    (firstCall : GuardedRun.run run first initial.polygon initial.capture initial.guards =
      ok (.Pending retained stop, firstBack, middle.polygon, middle.capture, middle.guards))
    (oversized : 256 < second.val.length) :
    ∃ totals,
      first_session owner target limit fuel first second rhs endpoint initial.polygon initial.capture initial.guards =
        ok ((.Refused (.Size second.len), retained.fuel), retainAttempts owner success.work,
          afterRhs, afterEndpoint, middle.polygon, middle.capture, middle.guards) ∧
      ChargedHistory success.staged owner.manifest ⟨target, limit⟩ success.issued
        retained.pending retained.fuel totals ∧
      Accounting success.issued retained.fuel totals owner.manifest ∧
      WorkBalance initial {} middle totals ∧
      retained.fuel.remaining.val + 1 + totals.calls = fuel.remaining.val := by
  have initialAccounting : Accounting success.issued run.fuel {} owner.manifest := by
    rw [success.fuel_retained]
    exact ⟨by simp [Totals.calls], by simp, by simp, by simp⟩
  obtain ⟨returned, called, post, firstTransport⟩ := run_public_total_transport success.projection.owner
    target limit rhs afterRhs endpoint afterEndpoint success.staged success.stageBack owner.manifest
    ⟨target, limit⟩ success.produced run first initial.polygon initial.capture initial.guards success.issued {}
    success.initial_charged_history initialAccounting firstAdmission
  have same := Result.ok.inj (called.symm.trans firstCall)
  subst returned
  obtain ⟨totals, history, counted, _, balance, _⟩ := post
  obtain ⟨secondBack, secondCall, _, secondTransport⟩ :=
    run_oversized_transport retained second middle.polygon middle.capture middle.guards oversized
  obtain ⟨value, settled, restored, _⟩ := settlement_total success
    (.Refused retained (.Size second.len)) totals history trivial
  have actual := first_pending owner target limit fuel first second rhs afterRhs endpoint afterEndpoint
    initial.polygon middle.polygon initial.capture middle.capture initial.guards middle.guards run back success.actual
    retained stop firstBack secondBack middle.polygon middle.capture middle.guards
    (.Refused retained (.Size second.len)) (putOutcome (.Refused retained (.Size second.len)) value)
    (.Refused (.Size second.len)) retained.fuel firstCall secondCall settled
  rw [secondTransport value, copy_run_put] at actual
  have firstLaw := firstTransport value
  change firstBack (.Pending (putRun retained value) stop) = putRun run value at firstLaw
  rw [firstLaw, copy_run_put, owner_transport success value, restored] at actual
  refine ⟨totals, actual, history, counted, balance, ?_⟩
  have paid := counted.fuel
  change retained.fuel.remaining.val + totals.calls = success.issued.remaining.val at paid
  have begun := success.fuel_paid
  omega

/-- Rebegin receives the exact owner, fuel and audit budgets returned by size refusal. -/
theorem oversized_first_rebegin_refused (first second : Slice GuardedRunInstruction) (budgets : Budgets)
    (oversized : 256 < first.val.length) (secondTarget : F64)
    (finalRhs : reference.rhs.AuditBudget) (finalEndpoint : EndpointBudget)
    (refusal : GuardedBeginRefusal) (nextBack : BeginReturned → GuardedEpisode)
    (begun : GuardedRun.begin (retainAttempts owner success.work) secondTarget limit run.fuel afterRhs afterEndpoint =
      ok (.Err refusal, nextBack, finalRhs, finalEndpoint)) :
    session_then_begin owner target secondTarget limit fuel first second rhs endpoint
        budgets.polygon budgets.capture budgets.guards =
      ok (⟨.Refused (.Size first.len), .Refused refusal.error, refusal.fuel⟩,
        nextBack (.Err refusal), finalRhs, finalEndpoint, budgets.polygon, budgets.capture, budgets.guards) ∧
      Nonempty (RefusalBalance (retainAttempts owner success.work) run.fuel refusal (nextBack (.Err refusal))) := by
  exact session_then_begin_refused owner target secondTarget limit fuel first second rhs afterRhs finalRhs
    endpoint afterEndpoint finalEndpoint budgets budgets (.Refused (.Size first.len)) run.fuel
    (retainAttempts owner success.work) (oversized_first_batch_refuses success first second budgets oversized).1
    refusal nextBack begun

/-- The second slice may be arbitrary when the actual first batch already returned Ready. -/
theorem ready_first_batch_skips_second (first second other : Slice GuardedRunInstruction)
    (initial final : Budgets) (prepared changed : PreparedGuardedDelay) (remaining : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun) (receipt : GuardedEpisodeDelay)
    (called : GuardedRun.run run first initial.polygon initial.capture initial.guards =
      ok (.Ready prepared remaining, runBack, final.polygon, final.capture, final.guards))
    (committed : PreparedGuardedDelay.commit prepared = ok (receipt, changed)) :
    first_session owner target limit fuel first second rhs endpoint initial.polygon initial.capture initial.guards =
      first_session owner target limit fuel first other rhs endpoint initial.polygon initial.capture initial.guards := by
  rw [first_ready owner target limit fuel first second rhs afterRhs endpoint afterEndpoint
    initial.polygon final.polygon initial.capture final.capture initial.guards final.guards run back success.actual
    prepared changed remaining runBack receipt called committed]
  rw [first_ready owner target limit fuel first other rhs afterRhs endpoint afterEndpoint
    initial.polygon final.polygon initial.capture final.capture initial.guards final.guards run back success.actual
    prepared changed remaining runBack receipt called committed]

/-- Complete Ready settlement imposes no admission contract on the unexecuted second batch. -/
theorem ready_first_batch_completes_without_second_admission (first second : Slice GuardedRunInstruction)
    (initial final : Budgets) (prepared : PreparedGuardedDelay) (remaining : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun)
    (firstAdmission : PublicRunAdmission owner.manifest first run.fuel)
    (called : GuardedRun.run run first initial.polygon initial.capture initial.guards =
      ok (.Ready prepared remaining, runBack, final.polygon, final.capture, final.guards)) :
    Nonempty (Navier.Verification.GuardedRunCaller.Completion success first second initial) := by
  exact first_session_total success first second initial firstAdmission
    (by intro retained stop firstBack polygon capture guards actual
        rw [called] at actual
        cases actual)

variable {first second : Slice GuardedRunInstruction} {initial : Budgets}
variable (completion : Navier.Verification.GuardedRunCaller.Completion success first second initial)
include completion

/-- Commit changes all six loan fields, while preserving the public context. -/
theorem ready_installs_all_six (prepared : PreparedGuardedDelay) (remaining : Fuel)
    (terminal : completion.outcome = .Ready prepared remaining) :
    first_session owner target limit fuel first second rhs endpoint initial.polygon initial.capture initial.guards =
      ok ((.Committed (GuardedInterval.committedReceipt prepared), remaining), committedOwner owner success.staged,
        afterRhs, afterEndpoint, completion.final.polygon, completion.final.capture, completion.final.guards) ∧
    (let restored := committedOwner owner success.staged
     restored.episode.simulation.state = success.staged.prepared.prepared.candidate ∧
     restored.episode.simulation.budget = success.staged.snapshot.delays ∧
     restored.episode.radius = success.staged.snapshot.radius ∧
     restored.episode.elapsed = success.staged.snapshot.elapsed ∧
     restored.episode.ordinal = success.staged.snapshot.ordinal ∧
     restored.episode.packet = success.staged.snapshot.status ∧ restored.manifest = owner.manifest ∧
     restored.episode.simulation.gate = owner.episode.simulation.gate) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simpa only [terminal, reportOf, outcomeFuel, finalOwner] using completion.actual

theorem pending_cancellation_restores_source (retained : GuardedRun) (stop : GuardedRunStop)
    (terminal : completion.outcome = .Pending retained stop) :
    first_session owner target limit fuel first second rhs endpoint initial.polygon initial.capture initial.guards =
      ok ((.Canceled stop, retained.fuel), retainAttempts owner success.work,
        afterRhs, afterEndpoint, completion.final.polygon, completion.final.capture, completion.final.guards) ∧
      retained.fuel.remaining.val + 1 + completion.totals.calls = fuel.remaining.val ∧
      WorkBalance initial {} completion.final completion.totals := by
  refine ⟨?_, ?_, completion.work_balance⟩
  · simpa only [terminal, reportOf, outcomeFuel, finalOwner] using completion.actual
  · simpa only [terminal, outcomeFuel] using completion.fuel_paid

theorem refused_cancellation_restores_source (retained : GuardedRun) (error : GuardedRunError)
    (terminal : completion.outcome = .Refused retained error) :
    first_session owner target limit fuel first second rhs endpoint initial.polygon initial.capture initial.guards =
      ok ((.Refused error, retained.fuel), retainAttempts owner success.work,
        afterRhs, afterEndpoint, completion.final.polygon, completion.final.capture, completion.final.guards) ∧
      retained.fuel.remaining.val + 1 + completion.totals.calls = fuel.remaining.val ∧
      WorkBalance initial {} completion.final completion.totals := by
  refine ⟨?_, ?_, completion.work_balance⟩
  · simpa only [terminal, reportOf, outcomeFuel, finalOwner] using completion.actual
  · simpa only [terminal, outcomeFuel] using completion.fuel_paid

/-- All work resources retain their separate cumulative balances through both batches. -/
theorem returned_work_and_capture_are_exact :
    completion.final.polygon.remaining.val + completion.totals.polygon = initial.polygon.remaining.val ∧
    completion.final.capture.remaining.val + completion.totals.capture = initial.capture.remaining.val ∧
    completion.final.guards.remaining.val + completion.totals.guards = initial.guards.remaining.val := by
  exact ⟨completion.work_balance.polygon, completion.work_balance.capture, completion.work_balance.guards⟩

end Successful

/-- Rebegin leaves the first call's polygon, capture and guard budgets unchanged. -/
theorem rebegin_keeps_all_work_budgets (target : F64) (limit : EndpointLimit)
    (first : SessionFields) (pair : PairFields) (evidence : RebeginEvidence target limit first pair) :
    pair.2.2.2.2.1 = first.2.2.2.2.1 ∧
      pair.2.2.2.2.2.1 = first.2.2.2.2.2.1 ∧
      pair.2.2.2.2.2.2 = first.2.2.2.2.2.2 := by
  cases evidence <;> exact ⟨rfl, rfl, rfl⟩

theorem rebegin_keeps_first_report (target : F64) (limit : EndpointLimit)
    (first : SessionFields) (pair : PairFields) (evidence : RebeginEvidence target limit first pair) :
    pair.1.first = first.1.1 := by
  cases evidence <;> rfl

/-- Admitted begin normality also composes with size refusal, without any manifest or slab bound. -/
theorem admitted_oversized_first_completes (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (budgets : Budgets)
    (inputs : Navier.Verification.GuardedRunBeginTotality.BeginInputs owner target limit fuel)
    (oversized : 256 < first.val.length) :
    ∃ returned, first_session owner target limit fuel first second rhs endpoint
      budgets.polygon budgets.capture budgets.guards = ok returned ∧
      Nonempty (FirstEvidence owner target limit fuel first second rhs endpoint budgets returned) ∧
      Navier.Verification.GuardedRunBeginTotality.OwnerAdmission returned.2.1 limit returned.1.2 := by
  exact first_session_admitted owner target limit fuel first second rhs endpoint budgets inputs
    (by intro run back afterRhs afterEndpoint begun small; omega)
    (by intro run back afterRhs afterEndpoint retained stop firstBack polygon capture guards begun actual
        obtain ⟨runBack, called, _⟩ := run_oversized run first budgets.polygon budgets.capture budgets.guards oversized
        rw [called] at actual
        cases actual)

end Navier.Verification.GuardedRunCallerRegressions
