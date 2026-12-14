import Navier.GuardedRunCallerSource.Funs
import Navier.Verification.GuardedRunLifecycle
import Navier.Verification.GuardedRunBeginTotality

/-! The actual executed-library caller returns its owner, reports and resources
through the callbacks of its actual public calls. -/
namespace Navier.Verification.GuardedRunCaller

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.Verification.EpisodeProducer
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.GuardedRunExecution
open Navier.Verification.GuardedRunExecution.LoanTransport
open Navier.Verification.GuardedRunBegin
open Navier.Verification.GuardedRunLifecycle
open Navier.Verification.GuardedRunBeginTotality
open public_session_tests

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

abbrev SessionFields := (SessionReport × Fuel) × GuardedEpisode × reference.rhs.AuditBudget ×
  EndpointBudget × PolygonBudget × PolygonCaptureBudget × CellGuardBudget

abbrev PairFields := SessionPairReport × GuardedEpisode × reference.rhs.AuditBudget ×
  EndpointBudget × PolygonBudget × PolygonCaptureBudget × CellGuardBudget

/-- Preserve the surrounding owner's context while forwarding precisely its six loans. -/
def copyRun (original changed : GuardedRun) : GuardedRun :=
  putRun original (loans changed.pending.staged)

def copyReady (original changed : PreparedGuardedDelay) : PreparedGuardedDelay :=
  { original with staged := putStaged original.staged (loans changed.staged) }

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem settle_ready (prepared changed : PreparedGuardedDelay) (fuel : Fuel)
    (receipt : GuardedEpisodeDelay)
    (committed : PreparedGuardedDelay.commit prepared = ok (receipt, changed)) :
    settle (.Ready prepared fuel) =
      ok ((.Committed receipt, fuel), .Ready (copyReady prepared changed) fuel) := by
  simp only [settle, committed, bind_tc_ok, copyReady, putStaged, loans]

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem settle_pending (run : GuardedRun) (stop : GuardedRunStop) :
    settle (.Pending run stop) = ok ((.Canceled stop, run.fuel), .Pending run stop) := by
  rfl

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem settle_refused (run : GuardedRun) (error : GuardedRunError) :
    settle (.Refused run error) = ok ((.Refused error, run.fuel), .Refused run error) := by
  rfl

section Branches

variable (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit) (fuel : Fuel)
variable (first second : Slice GuardedRunInstruction)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
variable (guards afterGuards : CellGuardBudget)
variable (run : GuardedRun) (beginBack : BeginReturned → GuardedEpisode)
variable (begun : GuardedRun.begin owner target limit fuel rhs endpoint =
  ok (.Ok run, beginBack, afterRhs, afterEndpoint))
include begun

theorem first_ready (prepared changed : PreparedGuardedDelay) (remaining : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun) (receipt : GuardedEpisodeDelay)
    (called : GuardedRun.run run first polygon capture guards =
      ok (.Ready prepared remaining, runBack, afterPolygon, afterCapture, afterGuards))
    (committed : PreparedGuardedDelay.commit prepared = ok (receipt, changed)) :
    first_session owner target limit fuel first second rhs endpoint polygon capture guards =
      ok ((.Committed receipt, remaining),
        beginBack (.Ok (copyRun run (runBack (.Ready (copyReady prepared changed) remaining)))),
        afterRhs, afterEndpoint, afterPolygon, afterCapture, afterGuards) := by
  simp only [first_session, begun, bind_tc_ok, called, settle_ready prepared changed remaining receipt committed]
  cases changed with | mk staged interval =>
    cases staged with | mk prepared radius elapsed ordinal packet next source snapshot =>
      cases prepared with | mk prepared assessment => cases prepared; rfl

theorem first_refused (retained : GuardedRun) (error : GuardedRunError)
    (runBack : GuardedRunOutcome → GuardedRun)
    (called : GuardedRun.run run first polygon capture guards =
      ok (.Refused retained error, runBack, afterPolygon, afterCapture, afterGuards)) :
    first_session owner target limit fuel first second rhs endpoint polygon capture guards =
      ok ((.Refused error, retained.fuel), beginBack (.Ok (copyRun run (runBack (.Refused retained error)))),
        afterRhs, afterEndpoint, afterPolygon, afterCapture, afterGuards) := by
  simp only [first_session, begun, bind_tc_ok, called, settle_refused]
  cases retained with | mk pending remaining =>
    cases pending with | mk staged manifest request checkpoint =>
      cases staged with | mk prepared radius elapsed ordinal packet next source snapshot =>
        cases prepared with | mk prepared assessment => cases prepared; rfl

theorem first_pending (retained : GuardedRun) (stop : GuardedRunStop)
    (firstBack secondBack : GuardedRunOutcome → GuardedRun)
    (middlePolygon : PolygonBudget) (middleCapture : PolygonCaptureBudget)
    (middleGuards : CellGuardBudget) (outcome settled : GuardedRunOutcome)
    (report : SessionReport) (remaining : Fuel)
    (firstCall : GuardedRun.run run first polygon capture guards =
      ok (.Pending retained stop, firstBack, middlePolygon, middleCapture, middleGuards))
    (secondCall : GuardedRun.run retained second middlePolygon middleCapture middleGuards =
      ok (outcome, secondBack, afterPolygon, afterCapture, afterGuards))
    (settledCall : settle outcome = ok ((report, remaining), settled)) :
    first_session owner target limit fuel first second rhs endpoint polygon capture guards =
      ok ((report, remaining), beginBack (.Ok (copyRun run
        (firstBack (.Pending (copyRun retained (secondBack settled)) stop)))),
        afterRhs, afterEndpoint, afterPolygon, afterCapture, afterGuards) := by
  simp only [first_session, begun, bind_tc_ok, firstCall, secondCall, settledCall]
  rfl

theorem first_ready_settled (prepared : PreparedGuardedDelay) (remaining returnedFuel : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun) (report : SessionReport) (value : Retained)
    (called : GuardedRun.run run first polygon capture guards =
      ok (.Ready prepared remaining, runBack, afterPolygon, afterCapture, afterGuards))
    (settled : settle (.Ready prepared remaining) =
      ok ((report, returnedFuel), putOutcome (.Ready prepared remaining) value)) :
    first_session owner target limit fuel first second rhs endpoint polygon capture guards =
      ok ((report, returnedFuel), beginBack (.Ok
        (copyRun run (runBack (putOutcome (.Ready prepared remaining) value)))),
        afterRhs, afterEndpoint, afterPolygon, afterCapture, afterGuards) := by
  simp only [first_session, begun, bind_tc_ok, called, settled]
  cases value with | mk state rest => cases rest with | mk accepted rest =>
    cases rest with | mk radius rest => cases rest with | mk elapsed rest =>
      cases rest; rfl

theorem first_refused_settled (retained : GuardedRun) (error : GuardedRunError)
    (remaining : Fuel) (runBack : GuardedRunOutcome → GuardedRun)
    (report : SessionReport) (value : Retained)
    (called : GuardedRun.run run first polygon capture guards =
      ok (.Refused retained error, runBack, afterPolygon, afterCapture, afterGuards))
    (settled : settle (.Refused retained error) =
      ok ((report, remaining), putOutcome (.Refused retained error) value)) :
    first_session owner target limit fuel first second rhs endpoint polygon capture guards =
      ok ((report, remaining), beginBack (.Ok
        (copyRun run (runBack (putOutcome (.Refused retained error) value)))),
        afterRhs, afterEndpoint, afterPolygon, afterCapture, afterGuards) := by
  simp only [first_session, begun, bind_tc_ok, called, settled]
  cases value with | mk state rest => cases rest with | mk accepted rest =>
    cases rest with | mk radius rest => cases rest with | mk elapsed rest =>
      cases rest; rfl

end Branches

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem copy_run_put (original : GuardedRun) (value : Retained) :
    copyRun original (putRun original value) = putRun original value := by
  unfold copyRun putRun putPending
  rw [loans_put]

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem copy_run_self (run : GuardedRun) : copyRun run run = run := by
  unfold copyRun putRun putPending
  rw [put_loans]

def reportOf : GuardedRunOutcome → SessionReport
  | .Ready prepared _ => .Committed (GuardedInterval.committedReceipt prepared)
  | .Pending _ stop => .Canceled stop
  | .Refused _ error => .Refused error

def finalOwner (owner : GuardedEpisode) (staged : StagedEpisodeDelay) (work : Std.U64) :
    GuardedRunOutcome → GuardedEpisode
  | .Ready _ _ => committedOwner owner staged
  | _ => retainAttempts owner work

def CommitCall : GuardedRunOutcome → Prop
  | .Ready prepared _ => ∃ remaining,
      PreparedGuardedDelay.commit prepared =
        ok (GuardedInterval.committedReceipt prepared, GuardedInterval.committedPrepared prepared remaining)
  | _ => True

inductive BatchPath (run : GuardedRun) (first second : Slice GuardedRunInstruction)
    (initial final : Budgets) : GuardedRunOutcome → Prop
  | ready (prepared : PreparedGuardedDelay) (fuel : Fuel) (back : GuardedRunOutcome → GuardedRun)
      (called : GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Ready prepared fuel, back, final.polygon, final.capture, final.guards)) :
      BatchPath run first second initial final (.Ready prepared fuel)
  | refused (retained : GuardedRun) (error : GuardedRunError) (back : GuardedRunOutcome → GuardedRun)
      (called : GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Refused retained error, back, final.polygon, final.capture, final.guards)) :
      BatchPath run first second initial final (.Refused retained error)
  | pending (retained : GuardedRun) (stop : GuardedRunStop) (outcome : GuardedRunOutcome)
      (firstBack secondBack : GuardedRunOutcome → GuardedRun) (middle : Budgets)
      (firstCall : GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Pending retained stop, firstBack, middle.polygon, middle.capture, middle.guards))
      (secondCall : GuardedRun.run retained second middle.polygon middle.capture middle.guards =
        ok (outcome, secondBack, final.polygon, final.capture, final.guards)) :
      BatchPath run first second initial final outcome

section Successful

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
variable (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
include success

private theorem original_loans_restored :
    restoreOwner owner success.work (loans success.staged) = retainAttempts owner success.work := by
  have retained := owner_transport success (loans run.pending.staged)
  have unchanged : putRun run (loans run.pending.staged) = run := by
    unfold putRun putPending
    rw [put_loans]
  rw [unchanged, success.custody] at retained
  have staged : run.pending.staged = success.staged := congrArg PendingGuardedDelay.staged success.pending_custody
  rw [staged] at retained
  exact retained.symm

/-- Settlement performs the emitted commit or cancel and derives all six final loans. -/
theorem settlement_total (outcome : GuardedRunOutcome) (totals : Totals)
    (ledger : OutcomeLedger success.staged owner.manifest ⟨target, limit⟩ success.issued totals outcome)
    (ready : OutcomeReadyEvidence success.staged owner.manifest outcome) :
    ∃ value : Retained,
      settle outcome = ok ((reportOf outcome, outcomeFuel outcome), putOutcome outcome value) ∧
      restoreOwner owner success.work value = finalOwner owner success.staged success.work outcome ∧
      CommitCall outcome := by
  cases outcome with
  | Ready prepared remainingFuel =>
    obtain ⟨ready⟩ := ready
    obtain ⟨remaining, committed, debit, _, installed, radius, elapsed, ordinal, packet, _⟩ :=
      produced_ready_commit success.projection.owner target limit rhs afterRhs endpoint afterEndpoint
        success.staged success.stageBack owner.manifest prepared ready success.produced
    obtain ⟨_, _, _, _, _, allowance, sourceDelays, attempted, accepted, _, _, _⟩ :=
      stage_success_custody success.projection.owner target limit rhs afterRhs endpoint afterEndpoint
        success.staged success.stageBack success.produced
    have sameWork : success.work = success.staged.snapshot.delays.attempts := by
      have paid := success.attempt_paid
      have attemptPaid : success.staged.snapshot.delays.attempts.val + 1 =
          owner.episode.simulation.budget.attempts.val := by
        simpa only [sourceDelays, Projection.owner, projectedOwner] using attempted
      scalar_tac
    have sameRemaining : remaining = success.staged.snapshot.delays.accepted := by scalar_tac
    have values : loans (GuardedInterval.committedPrepared prepared remaining).staged =
        (success.staged.prepared.prepared.candidate, success.staged.snapshot.delays.accepted,
          success.staged.snapshot.radius, success.staged.snapshot.elapsed,
          success.staged.snapshot.ordinal, success.staged.snapshot.status) := by
      simp only [loans, installed, radius, elapsed, ordinal, packet]
      rw [show (GuardedInterval.committedPrepared prepared remaining).staged.prepared.prepared.remaining =
        remaining from rfl, sameRemaining]
    refine ⟨loans (GuardedInterval.committedPrepared prepared remaining).staged, ?_, ?_, remaining, committed⟩
    · exact settle_ready prepared _ remainingFuel _ committed
    · simp only [values, finalOwner, sameWork]
      rfl
  | Pending retained stop =>
    have context := History.retained_context success.staged owner.manifest ⟨target, limit⟩ retained.pending
      (provenance success.staged owner.manifest ⟨target, limit⟩ success.issued retained.fuel retained.pending totals ledger)
    refine ⟨loans retained.pending.staged, ?_, ?_, trivial⟩
    · change settle (.Pending retained stop) = ok ((.Canceled stop, retained.fuel), .Pending (copyRun retained retained) stop)
      rw [copy_run_self]
      exact settle_pending retained stop
    · rw [context.1]
      exact original_loans_restored success
  | Refused retained error =>
    have context := History.retained_context success.staged owner.manifest ⟨target, limit⟩ retained.pending
      (provenance success.staged owner.manifest ⟨target, limit⟩ success.issued retained.fuel retained.pending totals ledger)
    refine ⟨loans retained.pending.staged, ?_, ?_, trivial⟩
    · change settle (.Refused retained error) = ok ((.Refused error, retained.fuel), .Refused (copyRun retained retained) error)
      rw [copy_run_self]
      exact settle_refused retained error
    · rw [context.1]
      exact original_loans_restored success

/-- Every returned field is fixed by the actual selected batch and settlement. -/
structure Completion (first second : Slice GuardedRunInstruction) (initial : Budgets) where
  outcome : GuardedRunOutcome
  final : Budgets
  totals : Totals
  actual : first_session owner target limit fuel first second rhs endpoint
      initial.polygon initial.capture initial.guards =
    ok ((reportOf outcome, outcomeFuel outcome), finalOwner owner success.staged success.work outcome,
      afterRhs, afterEndpoint, final.polygon, final.capture, final.guards)
  path : BatchPath run first second initial final outcome
  ledger : OutcomeLedger success.staged owner.manifest ⟨target, limit⟩ success.issued totals outcome
  accounting : Accounting success.issued (outcomeFuel outcome) totals owner.manifest
  fuel_paid : (outcomeFuel outcome).remaining.val + 1 + totals.calls = fuel.remaining.val
  work_balance : WorkBalance initial {} final totals
  committed : CommitCall outcome
  attempt_paid : success.work.val + 1 = owner.episode.simulation.budget.attempts.val

/-- Admission is required only for a batch actually reached and accepted by its size check. -/
theorem first_session_total (first second : Slice GuardedRunInstruction) (initial : Budgets)
    (firstAdmission : PublicRunAdmission owner.manifest first run.fuel)
    (secondAdmission : ∀ retained stop firstBack middlePolygon middleCapture middleGuards,
      GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Pending retained stop, firstBack, middlePolygon, middleCapture, middleGuards) →
      PublicRunAdmission owner.manifest second retained.fuel) :
    Nonempty (Completion success first second initial) := by
  have initialAccounting : Accounting success.issued run.fuel {} owner.manifest := by
    rw [success.fuel_retained]
    exact ⟨by simp [Totals.calls], by simp, by simp, by simp⟩
  obtain ⟨returned, firstCall, post, firstTransport⟩ := run_public_total_transport success.projection.owner
    target limit rhs afterRhs endpoint afterEndpoint success.staged success.stageBack
    owner.manifest ⟨target, limit⟩ success.produced run first
    initial.polygon initial.capture initial.guards success.issued {}
    success.initial_charged_history initialAccounting firstAdmission
  rcases returned with ⟨outcome, firstBack, middlePolygon, middleCapture, middleGuards⟩
  obtain ⟨between, ledger, counted, ready, balance, custody⟩ := post
  have originalPaid := success.fuel_paid
  cases outcome with
  | Ready prepared remaining =>
    obtain ⟨value, settled, restored, commit⟩ := settlement_total success (.Ready prepared remaining) between ledger ready
    have actual := first_ready_settled owner target limit fuel first second rhs afterRhs endpoint afterEndpoint
      initial.polygon middlePolygon initial.capture middleCapture initial.guards middleGuards
      run back success.actual prepared remaining remaining firstBack (reportOf (.Ready prepared remaining)) value firstCall settled
    rw [firstTransport value, copy_run_put, owner_transport success value, restored] at actual
    refine ⟨⟨.Ready prepared remaining, ⟨middlePolygon, middleCapture, middleGuards⟩, between,
      actual, .ready prepared remaining firstBack firstCall, ledger, counted, ?_, balance, commit, success.attempt_paid⟩⟩
    have paid := counted.fuel
    change remaining.remaining.val + between.calls = success.issued.remaining.val at paid
    change remaining.remaining.val + 1 + between.calls = fuel.remaining.val
    omega
  | Refused retained error =>
    obtain ⟨value, settled, restored, commit⟩ := settlement_total success (.Refused retained error) between ledger ready
    have actual := first_refused_settled owner target limit fuel first second rhs afterRhs endpoint afterEndpoint
      initial.polygon middlePolygon initial.capture middleCapture initial.guards middleGuards
      run back success.actual retained error retained.fuel firstBack (reportOf (.Refused retained error)) value firstCall settled
    rw [firstTransport value, copy_run_put, owner_transport success value, restored] at actual
    refine ⟨⟨.Refused retained error, ⟨middlePolygon, middleCapture, middleGuards⟩, between,
      actual, .refused retained error firstBack firstCall, ledger, counted, ?_, balance, commit, success.attempt_paid⟩⟩
    have paid := counted.fuel
    change retained.fuel.remaining.val + between.calls = success.issued.remaining.val at paid
    change retained.fuel.remaining.val + 1 + between.calls = fuel.remaining.val
    omega
  | Pending retained stop =>
    obtain ⟨returned, secondCall, post, secondTransport⟩ := run_public_total_transport success.projection.owner
      target limit rhs afterRhs endpoint afterEndpoint success.staged success.stageBack
      owner.manifest ⟨target, limit⟩ success.produced retained second
      middlePolygon middleCapture middleGuards success.issued between ledger counted
      (secondAdmission retained stop firstBack middlePolygon middleCapture middleGuards firstCall)
    rcases returned with ⟨outcome, secondBack, finalPolygon, finalCapture, finalGuards⟩
    obtain ⟨totals, ledger, counted, ready, finalBalance, _⟩ := post
    obtain ⟨value, settled, restored, commit⟩ := settlement_total success outcome totals ledger ready
    have actual := first_pending owner target limit fuel first second rhs afterRhs endpoint afterEndpoint
      initial.polygon finalPolygon initial.capture finalCapture initial.guards finalGuards run back success.actual
      retained stop firstBack secondBack middlePolygon middleCapture middleGuards outcome (putOutcome outcome value)
      (reportOf outcome) (outcomeFuel outcome) firstCall secondCall settled
    rw [secondTransport value, copy_run_put] at actual
    have firstLaw := firstTransport value
    change firstBack (.Pending (putRun retained value) stop) = putRun run value at firstLaw
    rw [firstLaw, copy_run_put, owner_transport success value, restored] at actual
    refine ⟨⟨outcome, ⟨finalPolygon, finalCapture, finalGuards⟩, totals, actual,
      .pending retained stop outcome firstBack secondBack ⟨middlePolygon, middleCapture, middleGuards⟩ firstCall secondCall,
      ledger, counted, ?_, WorkBalance.trans initial ⟨middlePolygon, middleCapture, middleGuards⟩
        ⟨finalPolygon, finalCapture, finalGuards⟩ {} between totals balance finalBalance, commit, success.attempt_paid⟩⟩
    have paid := counted.fuel
    omega

end Successful

/-- Refusal preserves every owner loan and records its separate begin and attempt debits. -/
structure RefusalBalance (owner : GuardedEpisode) (fuel : Fuel)
    (refusal : GuardedBeginRefusal) (restored : GuardedEpisode) where
  work : Std.U64
  attemptDebit : Nat
  beginDebit : Nat
  attempt_bounded : attemptDebit ≤ 1
  begin_bounded : beginDebit ≤ 1
  fuel_paid : refusal.fuel.remaining.val + beginDebit = fuel.remaining.val
  attempt_paid : work.val + attemptDebit = owner.episode.simulation.budget.attempts.val
  owner_retained : restored = retainAttempts owner work

theorem begin_refusal_balance (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (refusal : GuardedBeginRefusal) (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Err refusal, back, afterRhs, afterEndpoint)) :
    Nonempty (RefusalBalance owner fuel refusal (back (.Err refusal))) := by
  rcases begin_refusal_cases owner target limit fuel rhs afterRhs endpoint afterEndpoint refusal back actual with
    empty | ordinal | staged
  · obtain ⟨_, same, _, _, custody⟩ := empty
    refine ⟨⟨owner.episode.simulation.budget.attempts, 0, 0, by omega, by omega, ?_, by omega, ?_⟩⟩
    · rw [same]; simp
    · rw [custody]; rfl
  · obtain ⟨issued, _, paid, _, same, _, _, custody⟩ := ordinal
    refine ⟨⟨owner.episode.simulation.budget.attempts, 0, 1, by omega, by omega, ?_, by omega, ?_⟩⟩
    · rw [same]; exact paid
    · rw [custody]; rfl
  · obtain ⟨refused⟩ := staged
    exact ⟨⟨refused.work, refused.debit, 1, refused.debit_bounded, by omega,
      refused.begin_debit, refused.attempt_paid, refused.custody _⟩⟩

theorem first_session_begin_refused (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (initial : Budgets) (refusal : GuardedBeginRefusal) (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Err refusal, back, afterRhs, afterEndpoint)) :
    first_session owner target limit fuel first second rhs endpoint initial.polygon initial.capture initial.guards =
      ok ((.BeginRefused refusal.error, refusal.fuel), back (.Err refusal),
        afterRhs, afterEndpoint, initial.polygon, initial.capture, initial.guards) ∧
      Nonempty (RefusalBalance owner fuel refusal (back (.Err refusal))) := by
  refine ⟨?_, begin_refusal_balance owner target limit fuel rhs afterRhs endpoint afterEndpoint refusal back actual⟩
  simp only [first_session, actual, GuardedBeginRefusal.into_parts, bind_tc_ok]

section Rebegin

variable (owner : GuardedEpisode) (firstTarget secondTarget : F64) (limit : EndpointLimit) (fuel : Fuel)
variable (first second : Slice GuardedRunInstruction)
variable (rhs returnedRhs afterRhs : reference.rhs.AuditBudget)
variable (endpoint returnedEndpoint afterEndpoint : EndpointBudget)
variable (initial final : Budgets) (report : SessionReport) (returnedFuel : Fuel) (returnedOwner : GuardedEpisode)
variable (firstCall : first_session owner firstTarget limit fuel first second rhs endpoint
  initial.polygon initial.capture initial.guards =
    ok ((report, returnedFuel), returnedOwner, returnedRhs, returnedEndpoint,
      final.polygon, final.capture, final.guards))
include firstCall

/-- Rebegin uses precisely the first call's returned owner, fuel and audit budgets. -/
theorem session_then_begin_canceled (next : GuardedRun) (back : BeginReturned → GuardedEpisode)
    (begun : GuardedRun.begin returnedOwner secondTarget limit returnedFuel returnedRhs returnedEndpoint =
      ok (.Ok next, back, afterRhs, afterEndpoint)) :
    ∃ work, session_then_begin owner firstTarget secondTarget limit fuel first second rhs endpoint
        initial.polygon initial.capture initial.guards =
      ok (⟨report, .Canceled, next.fuel⟩, retainAttempts returnedOwner work, afterRhs, afterEndpoint,
        final.polygon, final.capture, final.guards) ∧
      next.fuel.remaining.val + 1 = returnedFuel.remaining.val ∧
      work.val + 1 = returnedOwner.episode.simulation.budget.attempts.val := by
  obtain ⟨success⟩ := begin_success returnedOwner secondTarget limit returnedFuel returnedRhs afterRhs
    returnedEndpoint afterEndpoint next back begun
  refine ⟨success.work, ?_, success.begin_debit, success.attempt_paid⟩
  have actual : session_then_begin owner firstTarget secondTarget limit fuel first second rhs endpoint
      initial.polygon initial.capture initial.guards =
    ok (⟨report, .Canceled, next.fuel⟩, back (.Ok (copyRun next next)), afterRhs, afterEndpoint,
      final.polygon, final.capture, final.guards) := by
    simp only [session_then_begin, firstCall, begun, GuardedRun.cancel, bind_tc_ok]
    rfl
  rw [copy_run_self, success.custody] at actual
  exact actual

theorem session_then_begin_refused (refusal : GuardedBeginRefusal) (back : BeginReturned → GuardedEpisode)
    (begun : GuardedRun.begin returnedOwner secondTarget limit returnedFuel returnedRhs returnedEndpoint =
      ok (.Err refusal, back, afterRhs, afterEndpoint)) :
    session_then_begin owner firstTarget secondTarget limit fuel first second rhs endpoint
        initial.polygon initial.capture initial.guards =
      ok (⟨report, .Refused refusal.error, refusal.fuel⟩, back (.Err refusal), afterRhs, afterEndpoint,
        final.polygon, final.capture, final.guards) ∧
      Nonempty (RefusalBalance returnedOwner returnedFuel refusal (back (.Err refusal))) := by
  refine ⟨?_, begin_refusal_balance returnedOwner secondTarget limit returnedFuel returnedRhs afterRhs
    returnedEndpoint afterEndpoint refusal back begun⟩
  simp only [session_then_begin, firstCall, begun, GuardedBeginRefusal.into_parts, bind_tc_ok]

end Rebegin

/-- The successful and refused entry branches retain their actual returned fields. -/
inductive FirstEvidence (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction) (rhs : reference.rhs.AuditBudget)
    (endpoint : EndpointBudget) (initial : Budgets) : SessionFields → Type
  | successful (afterRhs : reference.rhs.AuditBudget) (afterEndpoint : EndpointBudget)
      (run : GuardedRun) (back : BeginReturned → GuardedEpisode)
      (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
      (completion : Completion success first second initial) :
      FirstEvidence owner target limit fuel first second rhs endpoint initial
        ((reportOf completion.outcome, outcomeFuel completion.outcome),
          finalOwner owner success.staged success.work completion.outcome, afterRhs, afterEndpoint,
          completion.final.polygon, completion.final.capture, completion.final.guards)
  | refused (afterRhs : reference.rhs.AuditBudget) (afterEndpoint : EndpointBudget)
      (refusal : GuardedBeginRefusal) (back : BeginReturned → GuardedEpisode)
      (begun : GuardedRun.begin owner target limit fuel rhs endpoint =
        ok (.Err refusal, back, afterRhs, afterEndpoint))
      (balance : RefusalBalance owner fuel refusal (back (.Err refusal))) :
      FirstEvidence owner target limit fuel first second rhs endpoint initial
        ((.BeginRefused refusal.error, refusal.fuel), back (.Err refusal), afterRhs, afterEndpoint,
          initial.polygon, initial.capture, initial.guards)

/-- The initial begin's normal numerical return is an explicit premise. -/
theorem first_session_complete (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (initial : Budgets)
    (normal : ∃ returned back afterRhs afterEndpoint, GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint))
    (firstAdmission : ∀ run back afterRhs afterEndpoint,
      GuardedRun.begin owner target limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      PublicRunAdmission owner.manifest first run.fuel)
    (secondAdmission : ∀ run back afterRhs afterEndpoint retained stop firstBack middlePolygon middleCapture middleGuards,
      GuardedRun.begin owner target limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Pending retained stop, firstBack, middlePolygon, middleCapture, middleGuards) →
      PublicRunAdmission owner.manifest second retained.fuel) :
    ∃ returned, first_session owner target limit fuel first second rhs endpoint
      initial.polygon initial.capture initial.guards = ok returned ∧
      Nonempty (FirstEvidence owner target limit fuel first second rhs endpoint initial returned) := by
  obtain ⟨returned, back, afterRhs, afterEndpoint, begun⟩ := normal
  cases returned with
  | Ok run =>
    obtain ⟨success⟩ := begin_success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back begun
    obtain ⟨completion⟩ := first_session_total success first second initial
      (firstAdmission run back afterRhs afterEndpoint begun)
      (fun retained stop firstBack middlePolygon middleCapture middleGuards actual =>
        secondAdmission run back afterRhs afterEndpoint retained stop firstBack middlePolygon middleCapture middleGuards begun actual)
    exact ⟨_, completion.actual, ⟨.successful afterRhs afterEndpoint run back success completion⟩⟩
  | Err refusal =>
    obtain ⟨actual, balanced⟩ := first_session_begin_refused owner target limit fuel first second rhs afterRhs
      endpoint afterEndpoint initial refusal back begun
    obtain ⟨balance⟩ := balanced
    exact ⟨_, actual, ⟨.refused afterRhs afterEndpoint refusal back begun balance⟩⟩

/-- The second entry's evidence is indexed by the first entry's exact returned tuple. -/
inductive RebeginEvidence (secondTarget : F64) (limit : EndpointLimit) : SessionFields → PairFields → Type
  | canceled (report : SessionReport) (fuel : Fuel) (owner : GuardedEpisode)
      (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
      (budgets : Budgets) (next : GuardedRun) (back : BeginReturned → GuardedEpisode) (work : Std.U64)
      (begun : GuardedRun.begin owner secondTarget limit fuel rhs endpoint =
        ok (.Ok next, back, afterRhs, afterEndpoint))
      (fuel_paid : next.fuel.remaining.val + 1 = fuel.remaining.val)
      (attempt_paid : work.val + 1 = owner.episode.simulation.budget.attempts.val) :
      RebeginEvidence secondTarget limit
        ((report, fuel), owner, rhs, endpoint, budgets.polygon, budgets.capture, budgets.guards)
        (⟨report, .Canceled, next.fuel⟩, retainAttempts owner work, afterRhs, afterEndpoint,
          budgets.polygon, budgets.capture, budgets.guards)
  | refused (report : SessionReport) (fuel : Fuel) (owner : GuardedEpisode)
      (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
      (budgets : Budgets) (refusal : GuardedBeginRefusal) (back : BeginReturned → GuardedEpisode)
      (begun : GuardedRun.begin owner secondTarget limit fuel rhs endpoint =
        ok (.Err refusal, back, afterRhs, afterEndpoint))
      (balance : RefusalBalance owner fuel refusal (back (.Err refusal))) :
      RebeginEvidence secondTarget limit
        ((report, fuel), owner, rhs, endpoint, budgets.polygon, budgets.capture, budgets.guards)
        (⟨report, .Refused refusal.error, refusal.fuel⟩, back (.Err refusal), afterRhs, afterEndpoint,
          budgets.polygon, budgets.capture, budgets.guards)

/-- Compose both actual calls with explicit normal-return equations for both begins. -/
theorem session_then_begin_complete (owner : GuardedEpisode) (firstTarget secondTarget : F64)
    (limit : EndpointLimit) (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (initial : Budgets)
    (normal : ∃ returned back afterRhs afterEndpoint, GuardedRun.begin owner firstTarget limit fuel rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint))
    (firstAdmission : ∀ run back afterRhs afterEndpoint,
      GuardedRun.begin owner firstTarget limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      PublicRunAdmission owner.manifest first run.fuel)
    (secondAdmission : ∀ run back afterRhs afterEndpoint retained stop firstBack middlePolygon middleCapture middleGuards,
      GuardedRun.begin owner firstTarget limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Pending retained stop, firstBack, middlePolygon, middleCapture, middleGuards) →
      PublicRunAdmission owner.manifest second retained.fuel)
    (rebeginNormal : ∀ report returnedFuel returnedOwner returnedRhs returnedEndpoint polygon capture guards,
      first_session owner firstTarget limit fuel first second rhs endpoint
          initial.polygon initial.capture initial.guards =
        ok ((report, returnedFuel), returnedOwner, returnedRhs, returnedEndpoint, polygon, capture, guards) →
      ∃ returned back afterRhs afterEndpoint,
        GuardedRun.begin returnedOwner secondTarget limit returnedFuel returnedRhs returnedEndpoint =
          ok (returned, back, afterRhs, afterEndpoint)) :
    ∃ firstReturned pairReturned,
      first_session owner firstTarget limit fuel first second rhs endpoint
        initial.polygon initial.capture initial.guards = ok firstReturned ∧
      Nonempty (FirstEvidence owner firstTarget limit fuel first second rhs endpoint initial firstReturned) ∧
      session_then_begin owner firstTarget secondTarget limit fuel first second rhs endpoint
        initial.polygon initial.capture initial.guards = ok pairReturned ∧
      Nonempty (RebeginEvidence secondTarget limit firstReturned pairReturned) := by
  obtain ⟨firstReturned, firstCall, firstEvidence⟩ := first_session_complete owner firstTarget limit fuel first second
    rhs endpoint initial normal firstAdmission secondAdmission
  rcases firstReturned with ⟨⟨report, returnedFuel⟩, returnedOwner, returnedRhs, returnedEndpoint, polygon, capture, guards⟩
  obtain ⟨returned, back, afterRhs, afterEndpoint, begun⟩ :=
    rebeginNormal report returnedFuel returnedOwner returnedRhs returnedEndpoint polygon capture guards firstCall
  cases returned with
  | Ok next =>
    obtain ⟨work, actual, paid, attempted⟩ := session_then_begin_canceled owner firstTarget secondTarget limit fuel first second
      rhs returnedRhs afterRhs endpoint returnedEndpoint afterEndpoint initial ⟨polygon, capture, guards⟩
      report returnedFuel returnedOwner firstCall next back begun
    exact ⟨_, _, firstCall, firstEvidence, actual,
      ⟨.canceled report returnedFuel returnedOwner returnedRhs afterRhs returnedEndpoint afterEndpoint
        ⟨polygon, capture, guards⟩ next back work begun paid attempted⟩⟩
  | Err refusal =>
    obtain ⟨actual, balance⟩ := session_then_begin_refused owner firstTarget secondTarget limit fuel first second
      rhs returnedRhs afterRhs endpoint returnedEndpoint afterEndpoint initial ⟨polygon, capture, guards⟩
      report returnedFuel returnedOwner firstCall refusal back begun
    obtain ⟨balanced⟩ := balance
    exact ⟨_, _, firstCall, firstEvidence, actual,
      ⟨.refused report returnedFuel returnedOwner returnedRhs afterRhs returnedEndpoint afterEndpoint
        ⟨polygon, capture, guards⟩ refusal back begun balanced⟩⟩

omit [NavierSource.PublicOperations] in
theorem retained_owner_inputs (owner : GuardedEpisode) (limit : EndpointLimit)
    (inputs : OwnerInputs owner limit) (work : Std.U64) :
    OwnerInputs (retainAttempts owner work) limit :=
  ⟨inputs.marking_nonempty, inputs.bounded, inputs.source_shape, inputs.motion, inputs.limit_valid⟩

theorem committed_owner_inputs {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
    {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
    {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
    (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
    (inputs : OwnerInputs owner limit) : OwnerInputs (committedOwner owner success.staged) limit := by
  obtain ⟨_, _, candidate_shape⟩ := stage_returned_shape success.projection.owner target limit rhs afterRhs
    endpoint afterEndpoint success.staged success.stageBack success.produced
  exact ⟨inputs.marking_nonempty, inputs.bounded, candidate_shape, inputs.motion, inputs.limit_valid⟩

theorem final_owner_inputs {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
    {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
    {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
    (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
    (inputs : OwnerInputs owner limit) (outcome : GuardedRunOutcome) :
    OwnerInputs (finalOwner owner success.staged success.work outcome) limit := by
  cases outcome with
  | Ready prepared remaining => exact committed_owner_inputs success inputs
  | Pending retained stop => exact retained_owner_inputs owner limit inputs success.work
  | Refused retained error => exact retained_owner_inputs owner limit inputs success.work

/-- The exact returned owner carries source admission into every reached later begin. -/
theorem FirstEvidence.owner_admission {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit}
    {fuel : Fuel} {first second : Slice GuardedRunInstruction} {rhs : reference.rhs.AuditBudget}
    {endpoint : EndpointBudget} {initial : Budgets} {returned : SessionFields}
    (evidence : FirstEvidence owner target limit fuel first second rhs endpoint initial returned)
    (admission : OwnerAdmission owner limit fuel) :
    OwnerAdmission returned.2.1 limit returned.1.2 := by
  cases evidence with
  | successful afterRhs afterEndpoint run back success completion =>
    have nonempty : fuel.remaining ≠ 0#usize := by
      intro empty
      have paid := success.fuel_paid
      rw [empty] at paid
      scalar_tac
    have ordinal : U64.checked_add owner.episode.ordinal 1#u64 ≠ none := by
      rw [success.projection.ordinal_call]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    intro _ _
    exact final_owner_inputs success (admission nonempty ordinal) completion.outcome
  | refused afterRhs afterEndpoint refusal back begun balance =>
    intro nonempty ordinal
    have original_fuel : fuel.remaining ≠ 0#usize := by
      intro empty
      have paid := balance.fuel_paid
      rw [empty] at paid
      have positive : 0 < refusal.fuel.remaining.val := by scalar_tac
      scalar_tac
    have original_ordinal : U64.checked_add owner.episode.ordinal 1#u64 ≠ none := by
      simpa only [balance.owner_retained, retainAttempts] using ordinal
    rw [balance.owner_retained]
    exact retained_owner_inputs owner limit (admission original_fuel original_ordinal) balance.work

/-- Full caller normality follows from admitted inputs and native leaves, including typed begin refusal. -/
theorem first_session_admitted (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (initial : Budgets)
    (inputs : BeginInputs owner target limit fuel)
    (firstAdmission : ∀ run back afterRhs afterEndpoint,
      GuardedRun.begin owner target limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      PublicRunAdmission owner.manifest first run.fuel)
    (secondAdmission : ∀ run back afterRhs afterEndpoint retained stop firstBack middlePolygon middleCapture middleGuards,
      GuardedRun.begin owner target limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Pending retained stop, firstBack, middlePolygon, middleCapture, middleGuards) →
      PublicRunAdmission owner.manifest second retained.fuel) :
    ∃ returned, first_session owner target limit fuel first second rhs endpoint
      initial.polygon initial.capture initial.guards = ok returned ∧
      Nonempty (FirstEvidence owner target limit fuel first second rhs endpoint initial returned) ∧
      OwnerAdmission returned.2.1 limit returned.1.2 := by
  obtain ⟨returned, actual, ⟨evidence⟩⟩ := first_session_complete owner target limit fuel first second rhs endpoint
    initial (begin_total owner target limit fuel inputs rhs endpoint) firstAdmission secondAdmission
  exact ⟨returned, actual, ⟨evidence⟩, evidence.owner_admission inputs.1⟩

/-- Structural rebegin admission is derived; only second-target native leaves are supplied on its actual source. -/
theorem session_then_begin_admitted (owner : GuardedEpisode) (firstTarget secondTarget : F64)
    (limit : EndpointLimit) (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (initial : Budgets)
    (inputs : BeginInputs owner firstTarget limit fuel)
    (firstAdmission : ∀ run back afterRhs afterEndpoint,
      GuardedRun.begin owner firstTarget limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      PublicRunAdmission owner.manifest first run.fuel)
    (secondAdmission : ∀ run back afterRhs afterEndpoint retained stop firstBack middlePolygon middleCapture middleGuards,
      GuardedRun.begin owner firstTarget limit fuel rhs endpoint = ok (.Ok run, back, afterRhs, afterEndpoint) →
      GuardedRun.run run first initial.polygon initial.capture initial.guards =
        ok (.Pending retained stop, firstBack, middlePolygon, middleCapture, middleGuards) →
      PublicRunAdmission owner.manifest second retained.fuel)
    (rebeginNative : ∀ report returnedFuel returnedOwner returnedRhs returnedEndpoint polygon capture guards,
      first_session owner firstTarget limit fuel first second rhs endpoint
          initial.polygon initial.capture initial.guards =
        ok ((report, returnedFuel), returnedOwner, returnedRhs, returnedEndpoint, polygon, capture, guards) →
      NativeAdmission returnedOwner secondTarget returnedFuel) :
    ∃ firstReturned pairReturned,
      first_session owner firstTarget limit fuel first second rhs endpoint
        initial.polygon initial.capture initial.guards = ok firstReturned ∧
      Nonempty (FirstEvidence owner firstTarget limit fuel first second rhs endpoint initial firstReturned) ∧
      session_then_begin owner firstTarget secondTarget limit fuel first second rhs endpoint
        initial.polygon initial.capture initial.guards = ok pairReturned ∧
      Nonempty (RebeginEvidence secondTarget limit firstReturned pairReturned) := by
  obtain ⟨firstReturned, firstCall, firstEvidence, preserved⟩ := first_session_admitted owner firstTarget limit fuel first second
    rhs endpoint initial inputs firstAdmission secondAdmission
  rcases firstReturned with ⟨⟨report, returnedFuel⟩, returnedOwner, returnedRhs, returnedEndpoint, polygon, capture, guards⟩
  obtain ⟨returned, back, afterRhs, afterEndpoint, begun⟩ := begin_total returnedOwner secondTarget limit returnedFuel
    ⟨preserved, rebeginNative report returnedFuel returnedOwner returnedRhs returnedEndpoint polygon capture guards firstCall⟩
    returnedRhs returnedEndpoint
  cases returned with
  | Ok next =>
    obtain ⟨work, actual, paid, attempted⟩ := session_then_begin_canceled owner firstTarget secondTarget limit fuel first second
      rhs returnedRhs afterRhs endpoint returnedEndpoint afterEndpoint initial ⟨polygon, capture, guards⟩
      report returnedFuel returnedOwner firstCall next back begun
    exact ⟨_, _, firstCall, firstEvidence, actual,
      ⟨.canceled report returnedFuel returnedOwner returnedRhs afterRhs returnedEndpoint afterEndpoint
        ⟨polygon, capture, guards⟩ next back work begun paid attempted⟩⟩
  | Err refusal =>
    obtain ⟨actual, balance⟩ := session_then_begin_refused owner firstTarget secondTarget limit fuel first second
      rhs returnedRhs afterRhs endpoint returnedEndpoint afterEndpoint initial ⟨polygon, capture, guards⟩
      report returnedFuel returnedOwner firstCall refusal back begun
    obtain ⟨balanced⟩ := balance
    exact ⟨_, _, firstCall, firstEvidence, actual,
      ⟨.refused report returnedFuel returnedOwner returnedRhs afterRhs returnedEndpoint afterEndpoint
        ⟨polygon, capture, guards⟩ refusal back begun balanced⟩⟩

end Navier.Verification.GuardedRunCaller
