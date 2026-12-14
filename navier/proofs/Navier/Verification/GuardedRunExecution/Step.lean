import Navier.Verification.GuardedRunExecution.Ledger

/-! One complete actual generated iteration under the admitted source/model
profile. This proves dispatch and accounting, not native/source adequacy or
the semantic correspondence of the represented returned callbacks. -/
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
open Navier.Verification.GuardedRunReplacementTotality (SlabsValid)
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Input validity is required only for the replacement actually reached after
the in-range test and successful fuel charge. Ended/exhausted branches need none. -/
def ReachedReplacementInputs (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) : Prop :=
  ∀ slabs after, frame.instruction.val < count.val →
    Fuel.charge frame.fuel = ok (true, after) →
    Array.index_usize instructions frame.instruction = ok (.ReplaceAnalysis slabs) →
    SlabsValid slabs

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- Exhaustive normal totality of one exact emitted iteration. Every reached
helper is preceded by its actual successful charge, including refusal/stutter. -/
theorem step_total (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (issued : Fuel) (totals : Totals)
    (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued frame.pending frame.fuel totals)
    (inputs : ReachedReplacementInputs instructions count frame) :
    ∃ returned afterTotals, Step instructions count frame totals returned afterTotals := by
  by_cases ended : count.val ≤ frame.instruction.val
  · obtain ⟨back, actual⟩ := batch_ended instructions count frame ended
    exact ⟨_, _, ⟨actual, .batch ended back⟩⟩
  · have active : frame.instruction.val < count.val := by omega
    by_cases empty : frame.fuel.remaining = 0#usize
    · have charged := Navier.Verification.GuardedRun.charge_exhausted frame.fuel empty
      obtain ⟨back, actual⟩ := fuel_exhausted instructions count frame frame.fuel active charged
      exact ⟨_, _, ⟨actual, .exhausted active empty charged back⟩⟩
    · obtain ⟨after, charged, _⟩ := Navier.Verification.GuardedRun.charge_positive frame.fuel empty
      obtain ⟨selected, next, read, added, successor, inside⟩ :=
        active_index_and_successor instructions count frame.instruction count_bounded active
      have history := provenance staged manifest request issued frame.fuel frame.pending totals prior
      cases selected with
      | ReplaceAnalysis slabs =>
        have valid := inputs slabs after active charged read
        obtain ⟨_, returned, helperBack, polygon, capture, called, _⟩ :=
          Navier.Verification.GuardedRunHistory.replace_analysis_total owner target limit rhs afterRhs
            endpoint afterEndpoint staged stageBack manifest request bounded produced frame.pending
            history slabs frame.polygon frame.capture valid
        cases returned with
        | Ok replaced =>
          obtain ⟨back, actual⟩ := replace_success instructions count frame after slabs replaced
            helperBack polygon capture next active charged read called added
          exact ⟨_, _, ⟨actual, .replaced after slabs replaced helperBack polygon capture next
            active charged read called added successor inside back⟩⟩
        | Err refused =>
          obtain ⟨back, actual⟩ := replace_refusal instructions count frame after slabs refused
            helperBack polygon capture active charged read called
          exact ⟨_, _, ⟨actual, .refused after slabs refused helperBack polygon capture active
            charged read called back⟩⟩
      | Resume =>
        obtain ⟨returned, helperBack, guards, called, _⟩ :=
          Navier.Verification.GuardedRunHistory.resume_total owner target limit rhs afterRhs
            endpoint afterEndpoint staged stageBack manifest request bounded produced frame.pending
            history frame.guards
        cases returned with
        | Pending resumed =>
          obtain ⟨back, actual⟩ := resume_pending instructions count frame after resumed helperBack
            guards next active charged read called added
          exact ⟨_, _, ⟨actual, .resumed after resumed helperBack guards next active charged read
            called added successor inside back⟩⟩
        | Ready prepared =>
          obtain ⟨back, actual⟩ := resume_ready instructions count frame after prepared helperBack
            guards active charged read called
          exact ⟨_, _, ⟨actual, .ready after prepared helperBack guards active charged read called back⟩⟩

/-- Cumulative bounds and Ready evidence follow the existing ledger at the actual
returned fuel and owner. No extra callback or helper-admission hypothesis occurs. -/
theorem ledger_accounting (issued : Fuel) (totals : Totals) (returned : StepResult)
    (ledger : LedgerAt staged manifest request issued totals returned) :
    Accounting issued (returnedFuel returned) totals manifest ∧
      ReadyEvidenceAt staged manifest returned := by
  cases returned with
  | cont fields =>
    exact ⟨retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint staged
      stageBack manifest request bounded produced issued (Frame.decode fields).fuel
      (Frame.decode fields).pending totals ledger, True.intro⟩
  | done fields =>
    rcases fields with ⟨outcome, polygon, capture, guards, back⟩
    cases outcome with
    | Ready prepared fuel =>
      exact ready_accounting owner target limit rhs afterRhs endpoint afterEndpoint staged
        stageBack manifest request bounded produced issued fuel prepared totals ledger
    | Pending run stop =>
      exact ⟨retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint staged
        stageBack manifest request bounded produced issued run.fuel run.pending totals ledger,
        True.intro⟩
    | Refused run error =>
      exact ⟨retained_accounting owner target limit rhs afterRhs endpoint afterEndpoint staged
        stageBack manifest request bounded produced issued run.fuel run.pending totals ledger,
        True.intro⟩

/-- The complete single-step result: exact generated output (including callback),
branch certificate, extension of the retained ledger, cumulative work bounds and
Ready evidence. Semantic callback correspondence is intentionally separate. -/
theorem one_step (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (issued : Fuel) (totals : Totals)
    (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued frame.pending frame.fuel totals)
    (inputs : ReachedReplacementInputs instructions count frame) :
    ∃ returned afterTotals,
      Step instructions count frame totals returned afterTotals ∧
      LedgerAt staged manifest request issued afterTotals returned ∧
      Accounting issued (returnedFuel returned) afterTotals manifest ∧
      ReadyEvidenceAt staged manifest returned := by
  obtain ⟨returned, afterTotals, step⟩ := step_total owner target limit rhs afterRhs endpoint
    afterEndpoint staged stageBack manifest request bounded produced instructions count frame issued
    totals count_bounded prior inputs
  have ledger := Step.ledger_extension instructions count frame totals afterTotals returned
    staged manifest request issued prior step
  have counted := ledger_accounting owner target limit rhs afterRhs endpoint afterEndpoint staged
    stageBack manifest request bounded produced issued afterTotals returned ledger
  exact ⟨returned, afterTotals, step, ledger, counted.1, counted.2⟩

end Produced

end Navier.Verification.GuardedRunExecution
