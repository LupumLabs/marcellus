import Navier.Verification.GuardedRun
import Navier.Verification.GuardedRunHistory
import Navier.Verification.GuardedRunWorkAccounting

/-! Cumulative reached helper work with retained fuel and renewable caller budgets.
The ledger records actual calls; runner-to-ledger correspondence remains separate.
-/
namespace Navier.Verification.GuardedRunAccounting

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
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Natural counters avoid overflow in the mathematical cumulative ledger. -/
structure Totals where
  replacements : Nat := 0
  resumes : Nat := 0
  polygon : Nat := 0
  capture : Nat := 0
  guards : Nat := 0

def Totals.calls (totals : Totals) : Nat := totals.replacements + totals.resumes

def Totals.afterReplacement (totals : Totals) (polygon capture : Nat) : Totals :=
  { totals with
    replacements := totals.replacements + 1
    polygon := totals.polygon + polygon
    capture := totals.capture + capture }

def Totals.afterResume (totals : Totals) (guards : Nat) : Totals :=
  { totals with resumes := totals.resumes + 1, guards := totals.guards + guards }

/-- Each dispatched helper consumes the actual preceding fuel; work grants may differ. -/
inductive ChargedHistory (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (issued : Fuel) : PendingGuardedDelay → Fuel → Totals → Prop
  | initial (pending : PendingGuardedDelay) (back : PendingGuardedDelay → StagedEpisodeDelay)
      (factory : PendingGuardedDelay.from_staged staged manifest request = ok (pending, back)) :
      ChargedHistory staged manifest request issued pending issued {}
  | replacement (pending replaced : PendingGuardedDelay) (before after : Fuel) (totals : Totals)
      (slabs : Slice PolygonSlab) (polygon updated : PolygonBudget)
      (capture final : PolygonCaptureBudget) (back : AnalysisReturned → PendingGuardedDelay)
      (prior : ChargedHistory staged manifest request issued pending before totals)
      (charged : Fuel.charge before = ok (true, after))
      (called : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
        ok (.Ok replaced, back, updated, final)) :
      ChargedHistory staged manifest request issued replaced after
        (totals.afterReplacement (polygon.remaining.val - updated.remaining.val)
          (capture.remaining.val - final.remaining.val))
  | refusal (pending : PendingGuardedDelay) (refused : GuardedAnalysisRefusal)
      (before after : Fuel) (totals : Totals) (slabs : Slice PolygonSlab)
      (polygon updated : PolygonBudget) (capture final : PolygonCaptureBudget)
      (back : AnalysisReturned → PendingGuardedDelay)
      (prior : ChargedHistory staged manifest request issued pending before totals)
      (charged : Fuel.charge before = ok (true, after))
      (called : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
        ok (.Err refused, back, updated, final)) :
      ChargedHistory staged manifest request issued refused.pending after
        (totals.afterReplacement (polygon.remaining.val - updated.remaining.val)
          (capture.remaining.val - final.remaining.val))
  | resume (pending resumed : PendingGuardedDelay) (before after : Fuel) (totals : Totals)
      (budget updated : CellGuardBudget) (back : GuardedDelayProgress → PendingGuardedDelay)
      (prior : ChargedHistory staged manifest request issued pending before totals)
      (charged : Fuel.charge before = ok (true, after))
      (called : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, updated)) :
      ChargedHistory staged manifest request issued resumed after
        (totals.afterResume (budget.remaining.val - updated.remaining.val))

theorem provenance (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued remaining : Fuel) (pending : PendingGuardedDelay) (totals : Totals)
    (history : ChargedHistory staged manifest request issued pending remaining totals) :
    History staged manifest request pending := by
  induction history with
  | initial pending back factory => exact History.initial pending back factory
  | replacement pending replaced before after totals slabs polygon updated capture final back prior charged called ih =>
    exact History.replacement pending replaced slabs polygon updated capture final back ih called
  | refusal pending refused before after totals slabs polygon updated capture final back prior charged called ih =>
    exact History.refusal pending refused slabs polygon updated capture final back ih called
  | resume pending resumed before after totals budget updated back prior charged called ih =>
    exact History.resume pending resumed budget updated back ih called

/-- Cumulative work bounds count reached calls, including refusal and no-work resume. -/
structure Accounting (issued remaining : Fuel) (totals : Totals) (manifest : Manifest) : Prop where
  fuel : remaining.remaining.val + totals.calls = issued.remaining.val
  polygon : totals.polygon ≤ totals.replacements
  capture : totals.capture ≤ totals.replacements
  guards : totals.guards ≤ manifest.count.val * totals.resumes

theorem no_dispatch_after_exhaustion (before after : Fuel)
    (empty : before.remaining = 0#usize) : Fuel.charge before ≠ ok (true, after) := by
  rw [Navier.Verification.GuardedRun.charge_exhausted before empty]
  simp

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

theorem retained_accounting (issued remaining : Fuel) (pending : PendingGuardedDelay) (totals : Totals)
    (history : ChargedHistory staged manifest request issued pending remaining totals) :
    Accounting issued remaining totals manifest := by
  induction history with
  | initial pending back factory =>
    exact ⟨by simp [Totals.calls], by simp, by simp, by simp⟩
  | replacement pending replaced before after totals slabs polygon updated capture final back prior charged called ih =>
    have fuel := Navier.Verification.GuardedRun.charge_accounting before after true charged
    have work := GuardedRunWorkAccounting.replacement_work_bound pending slabs polygon updated
      capture final (.Ok replaced) back called
    obtain ⟨polygonMonotone, polygonCap, captureMonotone, captureCap⟩ := work
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Totals.afterReplacement, Totals.calls]
      have retained := ih.fuel
      simp only [Totals.calls] at retained
      simp only [↓reduceIte] at fuel
      omega
    · simp only [Totals.afterReplacement]
      have earlier := ih.polygon
      omega
    · simp only [Totals.afterReplacement]
      have earlier := ih.capture
      omega
    · exact ih.guards
  | refusal pending refused before after totals slabs polygon updated capture final back prior charged called ih =>
    have fuel := Navier.Verification.GuardedRun.charge_accounting before after true charged
    have work := GuardedRunWorkAccounting.replacement_work_bound pending slabs polygon updated
      capture final (.Err refused) back called
    obtain ⟨polygonMonotone, polygonCap, captureMonotone, captureCap⟩ := work
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Totals.afterReplacement, Totals.calls]
      have retained := ih.fuel
      simp only [Totals.calls] at retained
      simp only [↓reduceIte] at fuel
      omega
    · simp only [Totals.afterReplacement]
      have earlier := ih.polygon
      omega
    · simp only [Totals.afterReplacement]
      have earlier := ih.capture
      omega
    · exact ih.guards
  | resume pending resumed before after totals budget updated back prior charged called ih =>
    have valid := history_invariant owner target limit rhs afterRhs endpoint afterEndpoint
      staged stageBack manifest request pending bounded produced
      (provenance staged manifest request issued before pending totals prior)
    have work := GuardedRunWorkAccounting.resume_work_bound staged manifest request pending
      budget updated (.Pending resumed) back valid called
    have guardCap := work.2
    have fuel := Navier.Verification.GuardedRun.charge_accounting before after true charged
    refine ⟨?_, ih.polygon, ih.capture, ?_⟩
    · simp only [Totals.afterResume, Totals.calls]
      have retained := ih.fuel
      simp only [Totals.calls] at retained
      simp only [↓reduceIte] at fuel
      omega
    · simp only [Totals.afterResume, Nat.mul_add, Nat.mul_one]
      have earlier := ih.guards
      omega

theorem dispatched_calls_bounded (issued remaining : Fuel) (pending : PendingGuardedDelay) (totals : Totals)
    (history : ChargedHistory staged manifest request issued pending remaining totals) :
    totals.calls ≤ issued.remaining.val := by
  have counted := retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced issued remaining pending totals history
  have exact_debit := counted.fuel
  omega

end Produced

/-- Ready retains the final charged call and work; it has no pending successor. -/
inductive ReadyLedger (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) : PreparedGuardedDelay → Fuel → Totals → Prop
  | ready (pending : PendingGuardedDelay) (prepared : PreparedGuardedDelay)
      (before after : Fuel) (totals : Totals) (budget updated : CellGuardBudget)
      (back : GuardedDelayProgress → PendingGuardedDelay)
      (history : ChargedHistory staged manifest request issued pending before totals)
      (charged : Fuel.charge before = ok (true, after))
      (called : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, updated)) :
      ReadyLedger staged manifest request issued prepared after
        (totals.afterResume (budget.remaining.val - updated.remaining.val))

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

theorem ready_accounting (issued remaining : Fuel) (prepared : PreparedGuardedDelay) (totals : Totals)
    (ledger : ReadyLedger staged manifest request issued prepared remaining totals) :
    Accounting issued remaining totals manifest ∧ Nonempty (ReadyEvidence staged manifest prepared) := by
  cases ledger with
  | ready pending prepared before after totals budget updated back history charged called =>
    have provenance := provenance staged manifest request issued before pending totals history
    have valid := history_invariant owner target limit rhs afterRhs endpoint afterEndpoint
      staged stageBack manifest request pending bounded produced provenance
    have earlier := retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint
      staged stageBack manifest request bounded produced issued before pending totals history
    have work := GuardedRunWorkAccounting.resume_work_bound staged manifest request pending
      budget updated (.Ready prepared) back valid called
    have guardCap := work.2
    have fuel := Navier.Verification.GuardedRun.charge_accounting before remaining true charged
    refine ⟨⟨?_, earlier.polygon, earlier.capture, ?_⟩, ?_⟩
    · simp only [Totals.afterResume, Totals.calls]
      have retained := earlier.fuel
      simp only [Totals.calls] at retained
      simp only [↓reduceIte] at fuel
      omega
    · simp only [Totals.afterResume, Nat.mul_add, Nat.mul_one]
      have retained := earlier.guards
      omega
    · exact resume_ready_evidence staged manifest request pending prepared budget updated back valid called

theorem cancel_retains_accounting (issued remaining : Fuel) (pending : PendingGuardedDelay)
    (totals : Totals) (run restored : GuardedRun) (back : GuardedRun → PendingGuardedDelay)
    (returned : Fuel) (history : ChargedHistory staged manifest request issued pending remaining totals)
    (factory : GuardedRun.from_pending pending remaining = ok (run, back))
    (canceled : GuardedRun.cancel run = ok (returned, restored)) :
    Accounting issued returned totals manifest ∧ back restored = pending := by
  obtain ⟨retained, source⟩ := Navier.Verification.GuardedRun.factory_cancel_restores_pending
    pending remaining run restored back returned factory canceled
  refine ⟨?_, source⟩
  rw [retained]
  exact retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced issued remaining pending totals history

end Produced

end Navier.Verification.GuardedRunAccounting

/-- info: 'Navier.Verification.GuardedRunAccounting.provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccounting.provenance
/-- info: 'Navier.Verification.GuardedRunAccounting.no_dispatch_after_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccounting.no_dispatch_after_exhaustion
/-- info: 'Navier.Verification.GuardedRunAccounting.retained_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccounting.retained_accounting
/-- info: 'Navier.Verification.GuardedRunAccounting.dispatched_calls_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccounting.dispatched_calls_bounded
/-- info: 'Navier.Verification.GuardedRunAccounting.ready_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccounting.ready_accounting
/-- info: 'Navier.Verification.GuardedRunAccounting.cancel_retains_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunAccounting.cancel_retains_accounting
