import Navier.Verification.GuardedRunExecution.Step

/-! Actual-return callback custody for one emitted iteration. Only the callback
applied to its own returned value is observed; arbitrary payload behavior and
native exclusivity/disposal remain outside this conditional model theorem. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result ControlFlow
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Apply the represented callback to the six retained fields of this pending. -/
def pendingCallback (back : Callback) (pending : PendingGuardedDelay) : Retained :=
  back pending.staged.prepared.prepared.state pending.staged.prepared.prepared.remaining
    pending.staged.radius pending.staged.elapsed pending.staged.ordinal pending.staged.packet

def Frame.retainedCallback (frame : Frame) : Retained := pendingCallback frame.back frame.pending

/-- Continue observes the actual successor fields; Done observes the actual
returned outcome, rather than an arbitrary replacement payload. -/
def returnedCallback : StepResult → Retained
  | .cont fields => (Frame.decode fields).retainedCallback
  | .done (outcome, _, _, _, back) => back outcome

private def observeResult : Result StepResult → Option Retained
  | .ok returned => some (returnedCallback returned)
  | _ => none

/-- The exact emitted callback restores the same six-field tuple as the incoming
callback evaluated on the incoming pending. No callback-identity premise is used. -/
theorem Step.callback_custody (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (totals afterTotals : Totals) (returned : StepResult)
    (step : Step instructions count frame totals returned afterTotals) :
    returnedCallback returned = frame.retainedCallback := by
  have observed := congrArg observeResult step.actual
  cases step.dispatch with
  | batch ended back =>
    have stop : frame.instruction ≥ count := by scalar_tac
    simp only [body, GuardedRun.run_admitted_loop.body, if_pos stop] at observed
    change some frame.retainedCallback = some _ at observed
    exact (Option.some.inj observed).symm
  | exhausted active empty charged back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok] at observed
    change some frame.retainedCallback = some _ at observed
    exact (Option.some.inj observed).symm
  | replaced after slabs replaced helperBack polygon capture next active charged selected called added successor inside back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    obtain ⟨_, _, _, _, restored⟩ := replace_success_custody frame.pending slabs frame.polygon
      polygon frame.capture capture replaced helperBack called
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called, added] at observed
    change some (pendingCallback frame.back (helperBack (.Ok replaced))) = some _ at observed
    rw [restored] at observed
    exact (Option.some.inj observed).symm
  | refused after slabs refused helperBack polygon capture active charged selected called back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    have restored := (replace_refusal_custody frame.pending slabs frame.polygon polygon
      frame.capture capture refused helperBack called).2.1
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called, GuardedAnalysisRefusal.into_parts] at observed
    change some (pendingCallback frame.back (helperBack (.Err refused))) = some _ at observed
    rw [restored] at observed
    exact (Option.some.inj observed).symm
  | resumed after resumed helperBack guards next active charged selected called added successor inside back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    have restored := (resume_returned_custody frame.pending frame.guards guards
      (.Pending resumed) helperBack called).2
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called, added] at observed
    change some (pendingCallback frame.back (helperBack (.Pending resumed))) = some _ at observed
    rw [restored] at observed
    exact (Option.some.inj observed).symm
  | ready after prepared helperBack guards active charged selected called back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    have restored := (resume_returned_custody frame.pending frame.guards guards
      (.Ready prepared) helperBack called).2
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called] at observed
    change some (pendingCallback frame.back (helperBack (.Ready prepared))) = some _ at observed
    rw [restored] at observed
    exact (Option.some.inj observed).symm

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- The completed step milestone plus custody of the actual represented callback.
The premises and cumulative ledger are unchanged from `one_step`. -/
theorem one_step_with_callback (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (issued : Fuel) (totals : Totals)
    (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued frame.pending frame.fuel totals)
    (inputs : ReachedReplacementInputs instructions count frame) :
    ∃ returned afterTotals,
      Step instructions count frame totals returned afterTotals ∧
      LedgerAt staged manifest request issued afterTotals returned ∧
      Accounting issued (returnedFuel returned) afterTotals manifest ∧
      ReadyEvidenceAt staged manifest returned ∧
      returnedCallback returned = frame.retainedCallback := by
  obtain ⟨returned, afterTotals, step, ledger, counted, ready⟩ :=
    one_step owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack manifest request
      bounded produced instructions count frame issued totals count_bounded prior inputs
  exact ⟨returned, afterTotals, step, ledger, counted, ready,
    Step.callback_custody instructions count frame totals afterTotals returned step⟩

end Produced

end Navier.Verification.GuardedRunExecution
