import Navier.Verification.GuardedRunExecution.LoopInputs

/-! Termination and normal totality of the actual generated Aeneas loop.
The invariant carries existing charged history, retained fuel, actual budgets
and actual-return callback composition, with count minus instruction as measure. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def LoopInvariant (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) (origin : Frame) (initialTotals : Totals) (fields : LoopFields) : Prop :=
  ∃ totals,
    ChargedHistory staged manifest request issued (Frame.decode fields).pending
      (Frame.decode fields).fuel totals ∧
    origin.instruction.val ≤ (Frame.decode fields).instruction.val ∧
    (Frame.decode fields).fuel.remaining.val +
      ((Frame.decode fields).instruction.val - origin.instruction.val) = origin.fuel.remaining.val ∧
    (Frame.decode fields).retainedCallback = origin.retainedCallback ∧
    WorkBalance origin.budgets initialTotals (Frame.decode fields).budgets totals

def LoopPost (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) (origin : Frame) (initialTotals : Totals) (returned : DoneFields) : Prop :=
  ∃ totals,
    LedgerAt staged manifest request issued totals (.done returned) ∧
    Accounting issued (returnedFuel (.done returned)) totals manifest ∧
    ReadyEvidenceAt staged manifest (.done returned) ∧
    returnedCallback (.done returned) = origin.retainedCallback ∧
    WorkBalance origin.budgets initialTotals (returnedBudgets (.done returned)) totals

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- The actual generated loop terminates normally. The source/slab contract is
sufficient for the fuel-reachable suffix; an immediate terminal step can instead
use `runLoop_done` without any admission for the bypassed tail. -/
theorem loop_spec (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (origin : Frame) (issued : Fuel) (initialTotals : Totals)
    (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued origin.pending origin.fuel initialTotals)
    (inputs : FuelReachableInputs instructions count origin) :
    runLoop instructions count origin ⦃ LoopPost staged manifest request issued origin initialTotals ⦄ := by
  rw [runLoop_flattened]
  apply loop.spec_decr_nat
    (measure := fun fields : LoopFields => count.val - (Frame.decode fields).instruction.val)
    (inv := LoopInvariant staged manifest request issued origin initialTotals)
    (post := LoopPost staged manifest request issued origin initialTotals)
    (body := fun fields => body instructions count (Frame.decode fields))
    (x := origin.encode)
  · intro fields invariant
    obtain ⟨totals, history, lower, retained, callback, balance⟩ := invariant
    have admitted := reached_inputs_of_fuel_reachable instructions count origin (Frame.decode fields)
      inputs lower retained
    obtain ⟨returned, afterTotals, step, ledger, counted, ready, custody⟩ :=
      one_step_with_callback owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
        manifest request bounded produced instructions count (Frame.decode fields) issued totals
        count_bounded history admitted
    have localBalance := Step.work_balance owner target limit rhs afterRhs endpoint afterEndpoint staged
      stageBack manifest request bounded produced instructions count (Frame.decode fields) issued
      totals afterTotals returned history step
    have composed := WorkBalance.trans origin.budgets (Frame.decode fields).budgets
      (returnedBudgets returned) initialTotals totals afterTotals balance localBalance
    rw [step.actual]
    simp only [spec_ok]
    cases returned with
    | done final =>
      exact ⟨afterTotals, ledger, counted, ready, custody.trans callback, composed⟩
    | cont nextFields =>
      have index := Step.successor_index instructions count (Frame.decode fields) totals afterTotals
        nextFields step
      have debit := Step.continue_debit instructions count (Frame.decode fields) totals afterTotals
        nextFields step
      refine ⟨⟨afterTotals, ledger, ?_, ?_, custody.trans callback, composed⟩, ?_⟩
      · omega
      · omega
      · omega
  · refine ⟨initialTotals, prior, Nat.le_refl _, ?_, rfl, WorkBalance.refl origin.budgets initialTotals⟩
    simp only [Frame.decode_encode, Nat.sub_self, Nat.add_zero]

theorem loop_total (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (origin : Frame) (issued : Fuel) (initialTotals : Totals)
    (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued origin.pending origin.fuel initialTotals)
    (inputs : FuelReachableInputs instructions count origin) :
    ∃ returned, runLoop instructions count origin = ok returned ∧
      LoopPost staged manifest request issued origin initialTotals returned := by
  exact spec_imp_exists (loop_spec owner target limit rhs afterRhs endpoint afterEndpoint staged
    stageBack manifest request bounded produced instructions count origin issued initialTotals
    count_bounded prior inputs)

/-- The public statement names the actual emitted loop entry point directly. -/
theorem run_admitted_loop_total (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (origin : Frame) (issued : Fuel) (initialTotals : Totals)
    (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued origin.pending origin.fuel initialTotals)
    (inputs : FuelReachableInputs instructions count origin) :
    ∃ returned,
      GuardedRun.run_admitted_loop origin.back instructions count origin.polygon origin.capture origin.guards
        origin.pending.staged.prepared.prepared.state origin.pending.staged.prepared.prepared.remaining
        origin.pending.staged.prepared.prepared.candidate origin.pending.staged.prepared.prepared.acceptance
        origin.pending.staged.prepared.assessment origin.pending.staged.radius origin.pending.staged.elapsed
        origin.pending.staged.ordinal origin.pending.staged.packet origin.pending.staged.next
        origin.pending.staged.source origin.pending.staged.snapshot origin.pending.manifest origin.pending.request
        origin.pending.phase origin.fuel origin.instruction = ok returned ∧
      LoopPost staged manifest request issued origin initialTotals returned := by
  exact loop_total owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack manifest request
    bounded produced instructions count origin issued initialTotals count_bounded prior inputs

end Produced

end Navier.Verification.GuardedRunExecution
