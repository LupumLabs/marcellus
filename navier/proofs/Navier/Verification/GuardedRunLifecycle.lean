import Navier.Verification.GuardedRunBegin
import Navier.Verification.GuardedRunExecution.LoanTransport
import Navier.Verification.GuardedReadyInstallation

/-! A public successful begin, one actual finite batch and the returned Ready's
commit restore the actual public owner. Numerical normal-return equations and
the imported source/runtime adequacy boundaries remain explicit. -/
namespace Navier.Verification.GuardedRunLifecycle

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
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.GuardedRunExecution
open Navier.Verification.GuardedRunExecution.LoanTransport
open Navier.Verification.GuardedRunBegin

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

/-- The public owner frame accepts only six loans; the actual attempt debit is fixed. -/
def restoreOwner (owner : GuardedEpisode) (work : Std.U64) (value : Retained) : GuardedEpisode :=
  { owner with episode := { owner.episode with
    simulation := { owner.episode.simulation with
      state := value.1, budget := ⟨work, value.2.1⟩ },
    radius := value.2.2.1, elapsed := value.2.2.2.1,
    ordinal := value.2.2.2.2.1, packet := value.2.2.2.2.2 } }

/-- A specification of the installed public owner, not a replacement executable wrapper. -/
def committedOwner (owner : GuardedEpisode) (staged : StagedEpisodeDelay) : GuardedEpisode :=
  { owner with episode := { owner.episode with
    simulation := { owner.episode.simulation with
      state := staged.prepared.prepared.candidate, budget := staged.snapshot.delays },
    radius := staged.snapshot.radius, elapsed := staged.snapshot.elapsed,
    ordinal := staged.snapshot.ordinal, packet := staged.snapshot.status } }

/-- Strengthen the actual successful public wrapper to changed loan payloads. -/
theorem begin_wrapper_transport (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (run : GuardedRun)
    (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Ok run, back, afterRhs, afterEndpoint)) :
    ∃ issued pending guardedBack factoryBack,
      Fuel.charge fuel = ok (true, issued) ∧
      GuardedEpisode.begin_until_guarded owner target limit rhs endpoint =
        ok (.Ok pending, guardedBack, afterRhs, afterEndpoint) ∧
      GuardedRun.from_pending pending issued = ok (run, factoryBack) ∧
      ∀ value, back (.Ok (putRun run value)) = guardedBack (.Ok (putPending pending value)) := by
  by_cases empty : fuel.remaining = 0#usize
  · rw [begin_zero_fuel owner target limit fuel rhs endpoint empty] at actual
    cases actual
  obtain ⟨issued, charged, _⟩ := Navier.Verification.GuardedRun.charge_positive fuel empty
  simp! only [GuardedRun.begin, charged, bind_tc_ok, ↓reduceIte] at actual
  obtain ⟨fields, guarded_call, actual⟩ := bind_returned _ _ _ actual
  rcases fields with ⟨returned, guardedBack, nextRhs, nextEndpoint⟩
  cases returned with
  | Err error => cases actual
  | Ok pending =>
    obtain ⟨fields, factory_call, actual⟩ := bind_returned _ _ _ actual
    rcases fields with ⟨produced, factoryBack⟩
    simp! only [GuardedRun.from_pending, Result.ok.injEq, Prod.mk.injEq] at factory_call
    rcases factory_call with ⟨rfl, rfl⟩
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨issued, pending, guardedBack, _, charged, guarded_call, rfl, ?_⟩
    intro value
    cases value with | mk state rest => cases rest with | mk remaining rest =>
      cases rest with | mk radius rest => cases rest with | mk elapsed rest =>
        cases rest; rfl

theorem guarded_wrapper_transport (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PendingGuardedDelay) (back : PendingReturned → GuardedEpisode)
    (actual : GuardedEpisode.begin_until_guarded owner target limit rhs endpoint =
      ok (.Ok pending, back, afterRhs, afterEndpoint)) :
    ∃ staged stageBack factoryBack,
      ReferenceEpisode.stage_delay owner.episode target limit rhs endpoint =
        ok (.Ok staged, stageBack, afterRhs, afterEndpoint) ∧
      PendingGuardedDelay.from_staged staged owner.manifest ⟨target, limit⟩ = ok (pending, factoryBack) ∧
      ∀ value, back (.Ok (putPending pending value)) =
        { owner with episode := stageBack (.Ok (putStaged staged value)) } := by
  unfold GuardedEpisode.begin_until_guarded at actual
  obtain ⟨fields, stage_call, actual⟩ := bind_returned _ _ _ actual
  rcases fields with ⟨returned, stageBack, nextRhs, nextEndpoint⟩
  cases returned with
  | Err error => cases actual
  | Ok staged =>
    simp! only [manifest_clone, bind_tc_ok] at actual
    obtain ⟨fields, factory_call, actual⟩ := bind_returned _ _ _ actual
    rcases fields with ⟨produced, factoryBack⟩
    simp! only [PendingGuardedDelay.from_staged, Result.ok.injEq, Prod.mk.injEq] at factory_call
    rcases factory_call with ⟨rfl, rfl⟩
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨staged, stageBack, _, stage_call, rfl, ?_⟩
    intro value
    cases value with | mk state rest => cases rest with | mk remaining rest =>
      cases rest with | mk radius rest => cases rest with | mk elapsed rest =>
        cases rest; rfl

/-- Actual begin determines the public six-field callback, including its fixed spent attempt. -/
theorem begin_transport (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (run : GuardedRun) (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Ok run, back, afterRhs, afterEndpoint)) :
    ∃ work : Std.U64, work.val + 1 = owner.episode.simulation.budget.attempts.val ∧
      ∀ value, back (.Ok (putRun run value)) = restoreOwner owner work value := by
  obtain ⟨_, pending, guardedBack, _, _, guardedCall, _, publicLaw⟩ :=
    begin_wrapper_transport owner target limit fuel rhs afterRhs endpoint afterEndpoint run back actual
  obtain ⟨staged, referenceBack, _, referenceCall, _, guardedLaw⟩ :=
    guarded_wrapper_transport owner target limit rhs afterRhs endpoint afterEndpoint pending guardedBack guardedCall
  rcases stage_delay_returned owner.episode target limit rhs afterRhs endpoint afterEndpoint
      (.Ok staged) referenceBack referenceCall with early | called
  · cases early.2.1
  · obtain ⟨stage⟩ := called
    obtain ⟨work, paid, _, _, _, _, _, _, _, _, _, backward⟩ :=
      stage_success_custody stage.projection.owner target limit rhs afterRhs endpoint afterEndpoint
        staged stage.stageBack stage.called
    refine ⟨work, paid, ?_⟩
    intro value
    rw [publicLaw, guardedLaw, stage.backward, backward]
    rfl

section Successful

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
variable (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
include success

theorem owner_transport (value : Retained) :
    back (.Ok (putRun run value)) = restoreOwner owner success.work value := by
  obtain ⟨work, paid, transport⟩ := begin_transport owner target limit fuel rhs afterRhs endpoint
    afterEndpoint run back success.actual
  have same : work = success.work := by
    have accepted := success.attempt_paid
    scalar_tac
  rw [same] at transport
  exact transport value

/-- All returned owners and budgets come from the actual public batch. -/
theorem run_transport (bounded : owner.manifest.count.val ≤ 64)
    (instructions : Slice GuardedRunInstruction) (polygon : PolygonBudget)
    (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (count_bounded : instructions.val.length ≤ 256)
    (inputs : SliceFuelReachableInputs instructions run.fuel) :
    ∃ returned, GuardedRun.run run instructions polygon capture guards = ok returned ∧
      WrapperPost success.staged owner.manifest ⟨target, limit⟩ success.issued run
        ⟨polygon, capture, guards⟩ {} returned ∧
      (let (outcome, runBack, _, _, _) := returned
       ∀ value, back (.Ok (runBack (putOutcome outcome value))) = restoreOwner owner success.work value) := by
  obtain ⟨returned, called, post, law⟩ := run_total_transport success.projection.owner target limit
    rhs afterRhs endpoint afterEndpoint success.staged success.stageBack owner.manifest ⟨target, limit⟩
    bounded success.produced run instructions polygon capture guards success.issued {} count_bounded
    success.initial_charged_history inputs
  refine ⟨returned, called, post, ?_⟩
  rcases returned with ⟨outcome, runBack, afterPolygon, afterCapture, afterGuards⟩
  intro value
  rw [law]
  exact owner_transport success value

/-- The terminal receipt, budgets and public owner all come from the actual calls. -/
structure Completion (prepared : PreparedGuardedDelay) (remainingFuel : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun) (initial final : Budgets) where
  totals : Totals
  ledger : ReadyLedger success.staged owner.manifest ⟨target, limit⟩ success.issued
    prepared remainingFuel totals
  accounting : Accounting success.issued remainingFuel totals owner.manifest
  work_balance : WorkBalance initial {} final totals
  fuel_paid : remainingFuel.remaining.val + 1 + totals.calls = fuel.remaining.val
  ready : ReadyEvidence success.staged owner.manifest prepared
  remaining : Std.U64
  committed : PreparedGuardedDelay.commit prepared =
    ok (GuardedInterval.committedReceipt prepared, GuardedInterval.committedPrepared prepared remaining)
  accepted_paid : remaining.val + 1 = owner.episode.simulation.budget.accepted.val
  attempt_paid : success.staged.snapshot.delays.attempts.val + 1 =
    owner.episode.simulation.budget.attempts.val
  restored : back (.Ok (runBack (.Ready (GuardedInterval.committedPrepared prepared remaining) remainingFuel))) =
    committedOwner owner success.staged

/-- Commit the Ready returned by this public batch, then return its changed loans
through both actual callbacks. No second solve, check or call-fuel charge occurs. -/
theorem ready_completion (bounded : owner.manifest.count.val ≤ 64)
    (instructions : Slice GuardedRunInstruction)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (prepared : PreparedGuardedDelay) (remainingFuel : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun) (count_bounded : instructions.val.length ≤ 256)
    (inputs : SliceFuelReachableInputs instructions run.fuel)
    (actual : GuardedRun.run run instructions polygon capture guards =
      ok (.Ready prepared remainingFuel, runBack, afterPolygon, afterCapture, afterGuards)) :
    Nonempty (Completion success prepared remainingFuel runBack
      ⟨polygon, capture, guards⟩ ⟨afterPolygon, afterCapture, afterGuards⟩) := by
  obtain ⟨returned, called, post, transport⟩ := run_transport success bounded instructions
    polygon capture guards count_bounded inputs
  have same := Result.ok.inj (called.symm.trans actual)
  subst returned
  obtain ⟨totals, ledger, counted, ready, balance, _⟩ := post
  obtain ⟨ready⟩ := ready
  obtain ⟨remaining, committed, debit, _, installed, radius, elapsed, ordinal, packet, _⟩ :=
    produced_ready_commit success.projection.owner target limit rhs afterRhs endpoint afterEndpoint
      success.staged success.stageBack owner.manifest prepared ready success.produced
  obtain ⟨_, _, _, _, _, allowance, sourceDelays, attempted, accepted, _, _, _⟩ :=
    stage_success_custody success.projection.owner target limit rhs afterRhs endpoint afterEndpoint
      success.staged success.stageBack success.produced
  have attemptPaid : success.staged.snapshot.delays.attempts.val + 1 =
      owner.episode.simulation.budget.attempts.val := by
    simpa only [sourceDelays, Projection.owner, projectedOwner] using attempted
  have sameWork : success.work = success.staged.snapshot.delays.attempts := by
    have paid := success.attempt_paid
    scalar_tac
  have sameRemaining : remaining = success.staged.snapshot.delays.accepted := by scalar_tac
  have loanValues : loans (GuardedInterval.committedPrepared prepared remaining).staged =
      (success.staged.prepared.prepared.candidate, success.staged.snapshot.delays.accepted,
        success.staged.snapshot.radius, success.staged.snapshot.elapsed,
        success.staged.snapshot.ordinal, success.staged.snapshot.status) := by
    simp only [loans, installed, radius, elapsed, ordinal, packet]
    rw [show (GuardedInterval.committedPrepared prepared remaining).staged.prepared.prepared.remaining =
      remaining from rfl, sameRemaining]
  refine ⟨⟨totals, ledger, counted, balance, ?_, ready, remaining, committed, ?_, attemptPaid, ?_⟩⟩
  · have paid := success.fuel_paid
    have retained := counted.fuel
    change remainingFuel.remaining.val + totals.calls = success.issued.remaining.val at retained
    omega
  · exact debit.trans (congrArg (fun value : Std.U64 => value.val) allowance)
  · have transported := transport (loans (GuardedInterval.committedPrepared prepared remaining).staged)
    have sameOutcome : putOutcome (.Ready prepared remainingFuel)
        (loans (GuardedInterval.committedPrepared prepared remaining).staged) =
        .Ready (GuardedInterval.committedPrepared prepared remaining) remainingFuel := by
      rfl
    rw [sameOutcome] at transported
    rw [transported, loanValues, sameWork]
    rfl

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] success in
private theorem ready_last_resume (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (issued remaining : Fuel) (prepared : PreparedGuardedDelay)
    (totals : Totals) (ledger : ReadyLedger staged manifest request issued prepared remaining totals) :
    ∃ pending before prior budget updated resumeBack,
      ChargedHistory staged manifest request issued pending before prior ∧
      PendingGuardedDelay.resume pending budget = ok (.Ready prepared, resumeBack, updated) := by
  cases ledger with
  | ready pending prepared before after totals budget updated resumeBack history charged called =>
    exact ⟨pending, before, totals, budget, updated, resumeBack, history, called⟩

/-- The existing private installation kernel now bounds the actual restored public field. -/
theorem completion_semantics (prepared : PreparedGuardedDelay) (remainingFuel : Fuel)
    (runBack : GuardedRunOutcome → GuardedRun) (initial final : Budgets)
    (completion : Completion success prepared remainingFuel runBack initial final)
    (bounded : owner.manifest.count.val ≤ 64) (limitWord : Std.U64)
    (limit_origin : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (coherent : PolygonConstruction.CoherentSlabs
      (GuardedReadyAbsence.analysisInput success.staged owner.manifest prepared completion.ready)) :
    GuardedReadyAbsence.DeclaredBelow success.staged owner.manifest prepared completion.ready ∧
    (let restored := back (.Ok (runBack (.Ready
        (GuardedInterval.committedPrepared prepared completion.remaining) remainingFuel)))
     ∀ initialField : Navier.Endpoint.State
         (GuardedReadyAbsence.analysisRing success.staged owner.manifest prepared completion.ready),
       Navier.Endpoint.distance
         (GuardedReadyAbsence.sourceState success.staged owner.manifest prepared completion.ready) initialField ≤
           (PolygonMeaning.amountRadius success.staged.source.radius : ℝ) →
       Navier.Endpoint.distance
         (EpisodeEndpoint.field
           (GuardedReadyAbsence.analysisRing success.staged owner.manifest prepared completion.ready)
           restored.episode.simulation.state)
         ((GuardedReadyAbsence.analysisRing success.staged owner.manifest prepared completion.ready).endpoint
           (GuardedReadyAbsence.preparedDuration prepared) initialField) ≤
           (PolygonMeaning.amountRadius restored.episode.radius : ℝ)) := by
  obtain ⟨pending, before, totals, budget, updated, resumeBack, history, called⟩ :=
    ready_last_resume success.staged owner.manifest ⟨target, limit⟩ success.issued remainingFuel
      prepared completion.totals completion.ledger
  have valid := history_invariant success.projection.owner target limit rhs afterRhs endpoint
    afterEndpoint success.staged success.stageBack owner.manifest ⟨target, limit⟩ pending bounded
    success.produced (provenance success.staged owner.manifest ⟨target, limit⟩ success.issued
      before pending totals history)
  obtain ⟨installation⟩ := GuardedReadyInstallation.produced_ready_installation
    success.projection.owner target limitWord limit rhs afterRhs endpoint afterEndpoint success.staged
    success.stageBack owner.manifest ⟨target, limit⟩ pending prepared completion.ready budget updated
    resumeBack limit_origin success.produced valid called coherent
  refine ⟨installation.declared, ?_⟩
  dsimp only
  intro initialField prior
  have error := installation.installed_error initialField prior
  rw [installation.installed_state, installation.installed_radius] at error
  rw [completion.restored]
  exact error

end Successful

end Navier.Verification.GuardedRunLifecycle
