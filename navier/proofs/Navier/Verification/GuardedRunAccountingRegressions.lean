import Navier.Verification.GuardedRunAccounting

namespace Navier.Verification.GuardedRunAccountingRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A no-work helper is still dispatched and charged; caller credits remain untouched. -/
theorem no_work_resume_still_spends_fuel (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (issued before after : Fuel) (pending resumed : PendingGuardedDelay)
    (totals : Totals) (budget updated : CellGuardBudget)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (history : ChargedHistory staged manifest request issued pending before totals)
    (idle : NoGuardWork pending.phase) (charged : Fuel.charge before = ok (true, after))
    (called : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, updated)) :
    updated = budget ∧ after.remaining.val + 1 = before.remaining.val ∧
      ChargedHistory staged manifest request issued resumed after (totals.afterResume 0) ∧
      (totals.afterResume 0).calls = totals.calls + 1 ∧
      (totals.afterResume 0).guards = totals.guards := by
  obtain ⟨same, unchanged, restored⟩ :=
    resume_no_guard_work pending budget updated (.Pending resumed) back idle called
  have debit := Navier.Verification.GuardedRun.charge_accounting before after true charged
  have next := ChargedHistory.resume pending resumed before after totals budget updated back
    history charged called
  refine ⟨unchanged, by simpa only [↓reduceIte] using debit, ?_, ?_, ?_⟩
  · simpa only [unchanged, Nat.sub_self] using next
  · simp [Totals.afterResume, Totals.calls, Nat.add_assoc]
  · simp [Totals.afterResume]

/-- A failed charge cannot supply a dispatched-helper history edge. -/
theorem failed_charge_cannot_dispatch (before after : Fuel)
    (failed : Fuel.charge before = ok (false, after)) :
    ∀ dispatched, Fuel.charge before ≠ ok (true, dispatched) := by
  intro dispatched reached
  have conflicting := Result.ok.inj (failed.symm.trans reached)
  have impossible : false = true := congrArg Prod.fst conflicting
  cases impossible

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- Later external grants do not refund either reached refusal or the resume dispatch. -/
theorem refusal_then_resume_with_fresh_work_grants
    (issued before afterRefusal afterResume : Fuel) (pending resumed : PendingGuardedDelay)
    (totals : Totals) (history : ChargedHistory staged manifest request issued pending before totals)
    (slabs : Slice PolygonSlab) (polygon updated : PolygonBudget)
    (capture final : PolygonCaptureBudget) (refused : GuardedAnalysisRefusal)
    (replaceBack : AnalysisReturned → PendingGuardedDelay)
    (chargedReplacement : Fuel.charge before = ok (true, afterRefusal))
    (replacement : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Err refused, replaceBack, updated, final))
    (freshGuards reachedGuards : CellGuardBudget) (resumeBack : GuardedDelayProgress → PendingGuardedDelay)
    (chargedResume : Fuel.charge afterRefusal = ok (true, afterResume))
    (resumedCall : PendingGuardedDelay.resume refused.pending freshGuards =
      ok (.Pending resumed, resumeBack, reachedGuards)) :
    let reached := (totals.afterReplacement (polygon.remaining.val - updated.remaining.val)
      (capture.remaining.val - final.remaining.val)).afterResume
      (freshGuards.remaining.val - reachedGuards.remaining.val)
    ChargedHistory staged manifest request issued resumed afterResume reached ∧
      Accounting issued afterResume reached manifest ∧
      afterResume.remaining.val + totals.calls + 2 = issued.remaining.val ∧
      totals.polygon ≤ reached.polygon ∧ totals.capture ≤ reached.capture ∧ totals.guards ≤ reached.guards := by
  let refusedHistory := ChargedHistory.refusal pending refused before afterRefusal totals slabs
    polygon updated capture final replaceBack history chargedReplacement replacement
  let resumedHistory := ChargedHistory.resume refused.pending resumed afterRefusal afterResume
    (totals.afterReplacement (polygon.remaining.val - updated.remaining.val)
      (capture.remaining.val - final.remaining.val)) freshGuards reachedGuards resumeBack
    refusedHistory chargedResume resumedCall
  have counted := retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced issued afterResume resumed _ resumedHistory
  refine ⟨resumedHistory, counted, ?_, ?_, ?_, ?_⟩
  · have exactDebit := counted.fuel
    simp only [Totals.afterReplacement, Totals.afterResume, Totals.calls] at exactDebit ⊢
    omega
  · simp only [Totals.afterReplacement, Totals.afterResume]
    omega
  · simp only [Totals.afterReplacement, Totals.afterResume]
    omega
  · simp only [Totals.afterReplacement, Totals.afterResume]
    omega

/-- Renewed work budgets may be large; the finite manifest still caps reached guard credits. -/
theorem cumulative_guard_work_is_bounded_by_retained_dispatches
    (issued remaining : Fuel) (pending : PendingGuardedDelay) (totals : Totals)
    (history : ChargedHistory staged manifest request issued pending remaining totals) :
    totals.guards ≤ 64 * issued.remaining.val ∧
      totals.polygon ≤ issued.remaining.val ∧ totals.capture ≤ issued.remaining.val := by
  have counted := retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced issued remaining pending totals history
  have calls := dispatched_calls_bounded owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced issued remaining pending totals history
  have resumes : totals.resumes ≤ issued.remaining.val := by
    simp only [Totals.calls] at calls
    omega
  have replacements : totals.replacements ≤ issued.remaining.val := by
    simp only [Totals.calls] at calls
    omega
  exact ⟨counted.guards.trans (Nat.mul_le_mul bounded resumes),
    counted.polygon.trans replacements, counted.capture.trans replacements⟩

/-- Ready carries the final resume debit and the original source's complete coverage. -/
theorem ready_keeps_last_call_and_coverage (issued remaining : Fuel) (prepared : PreparedGuardedDelay)
    (totals : Totals) (ledger : ReadyLedger staged manifest request issued prepared remaining totals) :
    remaining.remaining.val + totals.calls = issued.remaining.val ∧
      totals.guards ≤ manifest.count.val * totals.resumes ∧
      Nonempty (ReadyEvidence staged manifest prepared) := by
  obtain ⟨counted, evidence⟩ := ready_accounting owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced issued remaining prepared totals ledger
  exact ⟨counted.fuel, counted.guards, evidence⟩

/-- Restoring the same actual cancellation payload preserves cumulative reached work. -/
theorem cancellation_cannot_refund_reached_calls (issued remaining returned : Fuel)
    (pending : PendingGuardedDelay) (totals : Totals) (run restored : GuardedRun)
    (back : GuardedRun → PendingGuardedDelay)
    (history : ChargedHistory staged manifest request issued pending remaining totals)
    (factory : GuardedRun.from_pending pending remaining = ok (run, back))
    (canceled : GuardedRun.cancel run = ok (returned, restored)) :
    returned.remaining.val + totals.calls = issued.remaining.val ∧ back restored = pending := by
  obtain ⟨counted, same⟩ := cancel_retains_accounting owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced issued remaining pending totals run restored
    back returned history factory canceled
  exact ⟨counted.fuel, same⟩

end Produced

end Navier.Verification.GuardedRunAccountingRegressions

/-- info: 'Navier.Verification.GuardedRunAccountingRegressions.no_work_resume_still_spends_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccountingRegressions.no_work_resume_still_spends_fuel
/-- info: 'Navier.Verification.GuardedRunAccountingRegressions.failed_charge_cannot_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccountingRegressions.failed_charge_cannot_dispatch
/-- info: 'Navier.Verification.GuardedRunAccountingRegressions.refusal_then_resume_with_fresh_work_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccountingRegressions.refusal_then_resume_with_fresh_work_grants
/-- info: 'Navier.Verification.GuardedRunAccountingRegressions.cumulative_guard_work_is_bounded_by_retained_dispatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccountingRegressions.cumulative_guard_work_is_bounded_by_retained_dispatches
/-- info: 'Navier.Verification.GuardedRunAccountingRegressions.ready_keeps_last_call_and_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccountingRegressions.ready_keeps_last_call_and_coverage
/-- info: 'Navier.Verification.GuardedRunAccountingRegressions.cancellation_cannot_refund_reached_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccountingRegressions.cancellation_cannot_refund_reached_calls
