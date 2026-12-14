import Navier.Verification.GuardedRunExecution.Public

/-! Transport of the six borrowed fields through the actual emitted callbacks.
Only the loans of the actual returned variant are changed. These record updates
are proof observations; execution remains the imported generated loop. -/
namespace Navier.Verification.GuardedRunExecution.LoanTransport

open Aeneas Aeneas.Std Result ControlFlow WP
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
open Navier.Verification.GuardedRunExecution
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def loans (staged : StagedEpisodeDelay) : Retained :=
  (staged.prepared.prepared.state, staged.prepared.prepared.remaining,
    staged.radius, staged.elapsed, staged.ordinal, staged.packet)

def putStaged (staged : StagedEpisodeDelay) (value : Retained) : StagedEpisodeDelay :=
  { staged with
    prepared := { staged.prepared with prepared := { staged.prepared.prepared with
      state := value.1, remaining := value.2.1 } },
    radius := value.2.2.1, elapsed := value.2.2.2.1,
    ordinal := value.2.2.2.2.1, packet := value.2.2.2.2.2 }

def putPending (pending : PendingGuardedDelay) (value : Retained) : PendingGuardedDelay :=
  { pending with staged := putStaged pending.staged value }

def putRun (run : GuardedRun) (value : Retained) : GuardedRun :=
  { run with pending := putPending run.pending value }

def putOutcome (outcome : GuardedRunOutcome) (value : Retained) : GuardedRunOutcome :=
  match outcome with
  | .Ready prepared fuel => .Ready { prepared with staged := putStaged prepared.staged value } fuel
  | .Pending run stop => .Pending (putRun run value) stop
  | .Refused run error => .Refused (putRun run value) error

def applyCallback (back : Callback) (value : Retained) : Retained :=
  back value.1 value.2.1 value.2.2.1 value.2.2.2.1 value.2.2.2.2.1 value.2.2.2.2.2

def returnedLoans : StepResult → Retained → Retained
  | .cont fields => applyCallback (Frame.decode fields).back
  | .done (outcome, _, _, _, back) => fun value => back (putOutcome outcome value)

private def observe : Result StepResult → Option (Retained → Retained)
  | .ok returned => some (returnedLoans returned)
  | _ => none

theorem loans_put (staged : StagedEpisodeDelay) (value : Retained) :
    loans (putStaged staged value) = value := by
  cases value with | mk state rest => cases rest with | mk remaining rest =>
    cases rest with | mk radius rest => cases rest with | mk elapsed rest =>
      cases rest; rfl

theorem put_loans (staged : StagedEpisodeDelay) : putStaged staged (loans staged) = staged := by
  cases staged with
  | mk prepared radius elapsed ordinal packet next source snapshot =>
    cases prepared with | mk prepared assessment => cases prepared; rfl

/-- Every branch forwards arbitrary loans through its actual returned variant. -/
theorem step_transport (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (totals afterTotals : Totals) (returned : StepResult)
    (step : Step instructions count frame totals returned afterTotals) :
    returnedLoans returned = applyCallback frame.back := by
  have observed := congrArg observe step.actual
  cases step.dispatch with
  | batch ended back =>
    have stop : frame.instruction ≥ count := by scalar_tac
    simp only [body, GuardedRun.run_admitted_loop.body, if_pos stop] at observed
    exact (Option.some.inj observed).symm
  | exhausted active empty charged back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok] at observed
    exact (Option.some.inj observed).symm
  | replaced after slabs replaced helperBack polygon capture next active charged selected called added successor inside back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    obtain ⟨_, _, _, backward, _⟩ := replace_success_custody frame.pending slabs frame.polygon
      polygon frame.capture capture replaced helperBack called
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called, added, backward] at observed
    exact (Option.some.inj observed).symm
  | refused after slabs refused helperBack polygon capture active charged selected called back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    have backward := (replace_refusal_custody frame.pending slabs frame.polygon polygon
      frame.capture capture refused helperBack called).2.2.1
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called, GuardedAnalysisRefusal.into_parts, backward] at observed
    exact (Option.some.inj observed).symm
  | resumed after resumed helperBack guards next active charged selected called added successor inside back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    have backward := (resume_returned_custody frame.pending frame.guards guards
      (.Pending resumed) helperBack called).1.backward
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called, added, backward] at observed
    exact (Option.some.inj observed).symm
  | ready after prepared helperBack guards active charged selected called back =>
    have stop : ¬ frame.instruction ≥ count := by scalar_tac
    have backward := (resume_returned_custody frame.pending frame.guards guards
      (.Ready prepared) helperBack called).1.backward
    simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop, charged, bind_tc_ok,
      selected, called, backward] at observed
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

/-- The callback invariant is pointwise, so a later commit can return changed loans. -/
theorem loop_transport (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (origin : Frame) (issued : Fuel) (initialTotals : Totals)
    (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued origin.pending origin.fuel initialTotals)
    (inputs : FuelReachableInputs instructions count origin) :
    ∃ returned, runLoop instructions count origin = ok returned ∧
      returnedLoans (.done returned) = applyCallback origin.back := by
  apply spec_imp_exists
  rw [runLoop_flattened]
  apply loop.spec_decr_nat
    (measure := fun fields : LoopFields => count.val - (Frame.decode fields).instruction.val)
    (inv := fun fields : LoopFields => ∃ totals,
      ChargedHistory staged manifest request issued (Frame.decode fields).pending
        (Frame.decode fields).fuel totals ∧
      origin.instruction.val ≤ (Frame.decode fields).instruction.val ∧
      (Frame.decode fields).fuel.remaining.val +
        ((Frame.decode fields).instruction.val - origin.instruction.val) = origin.fuel.remaining.val ∧
      applyCallback (Frame.decode fields).back = applyCallback origin.back)
    (post := fun returned => returnedLoans (.done returned) = applyCallback origin.back)
    (body := fun fields => body instructions count (Frame.decode fields))
    (x := origin.encode)
  · intro fields invariant
    obtain ⟨totals, history, lower, fuel, callback⟩ := invariant
    have admitted := reached_inputs_of_fuel_reachable instructions count origin (Frame.decode fields)
      inputs lower fuel
    obtain ⟨returned, afterTotals, step, ledger, _, _⟩ :=
      one_step owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
        manifest request bounded produced instructions count (Frame.decode fields) issued totals
        count_bounded history admitted
    have transport := step_transport instructions count (Frame.decode fields) totals afterTotals returned step
    rw [step.actual]
    simp only [spec_ok]
    cases returned with
    | done final => exact transport.trans callback
    | cont nextFields =>
      have index := Step.successor_index instructions count (Frame.decode fields) totals afterTotals nextFields step
      have debit := Step.continue_debit instructions count (Frame.decode fields) totals afterTotals nextFields step
      exact ⟨⟨afterTotals, ledger, by omega, by omega, transport.trans callback⟩, by omega⟩
  · exact ⟨initialTotals, prior, Nat.le_refl _, by simp only [Frame.decode_encode, Nat.sub_self, Nat.add_zero], rfl⟩

end Produced

/-- The admitted wrapper reconstructs only the incoming runner's six borrowed fields. -/
theorem admitted_transport (self : GuardedRun)
    (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (outcome : GuardedRunOutcome)
    (loopBack : GuardedRunOutcome → Retained)
    (actual : runLoop instructions count (runFrame self polygon capture guards) =
      ok (outcome, afterPolygon, afterCapture, afterGuards, loopBack))
    (transport : returnedLoans (.done (outcome, afterPolygon, afterCapture, afterGuards, loopBack)) =
      applyCallback (runFrame self polygon capture guards).back) :
    ∃ back, GuardedRun.run_admitted self instructions count polygon capture guards =
      ok (outcome, back, afterPolygon, afterCapture, afterGuards) ∧
      ∀ value, back (putOutcome outcome value) = putRun self value := by
  simp only [runLoop, runFrame] at actual
  simp only [GuardedRun.run_admitted, actual, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  intro value
  have law := congrFun transport value
  simp only [returnedLoans, applyCallback, runFrame] at law
  simp only [law]
  rfl

/-- Public copying and admission retain the admitted callback's variant-preserving law. -/
theorem public_transport (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (array : Array GuardedRunInstruction 256#usize)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (outcome : GuardedRunOutcome)
    (admittedBack : GuardedRunOutcome → GuardedRun)
    (bounded : instructions.val.length ≤ 256)
    (copied : copy_instructions instructions instructions.len = ok array)
    (actual : GuardedRun.run_admitted self array instructions.len polygon capture guards =
      ok (outcome, admittedBack, afterPolygon, afterCapture, afterGuards))
    (transport : ∀ value, admittedBack (putOutcome outcome value) = putRun self value) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (outcome, back, afterPolygon, afterCapture, afterGuards) ∧
      ∀ value, back (putOutcome outcome value) = putRun self value := by
  have small : ¬ instructions.len > MAX_INSTRUCTIONS := by
    simp only [MAX_INSTRUCTIONS]
    scalar_tac
  simp only [GuardedRun.run, small, ↓reduceIte, copied, bind_tc_ok, actual]
  refine ⟨_, rfl, ?_⟩
  intro value
  simp only [transport]
  rfl

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- The complete public batch keeps its existing ledger and transports changed loans. -/
theorem run_total_transport (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (issued : Fuel) (initialTotals : Totals) (count_bounded : instructions.val.length ≤ 256)
    (prior : ChargedHistory staged manifest request issued self.pending self.fuel initialTotals)
    (inputs : SliceFuelReachableInputs instructions self.fuel) :
    ∃ returned, GuardedRun.run self instructions polygon capture guards = ok returned ∧
      WrapperPost staged manifest request issued self ⟨polygon, capture, guards⟩ initialTotals returned ∧
      (let (outcome, back, _, _, _) := returned
       ∀ value, back (putOutcome outcome value) = putRun self value) := by
  obtain ⟨array, copied, _⟩ := copy_instructions_total instructions instructions.len rfl count_bounded
  have reached := fuel_reachable_inputs_of_slice instructions array self polygon capture guards
    count_bounded copied inputs
  obtain ⟨returned, called, transport⟩ := loop_transport owner target limit rhs afterRhs endpoint
    afterEndpoint staged stageBack manifest request bounded produced array instructions.len
    (runFrame self polygon capture guards) issued initialTotals (by scalar_tac) prior reached
  rcases returned with ⟨outcome, afterPolygon, afterCapture, afterGuards, loopBack⟩
  obtain ⟨admittedBack, admitted, admittedLaw⟩ := admitted_transport self array instructions.len
    polygon afterPolygon capture afterCapture guards afterGuards outcome loopBack called transport
  obtain ⟨back, publicRun, law⟩ := public_transport self instructions array polygon afterPolygon
    capture afterCapture guards afterGuards outcome admittedBack count_bounded copied admitted admittedLaw
  obtain ⟨existing, existingCall, existingPost⟩ := run_total owner target limit rhs afterRhs endpoint
    afterEndpoint staged stageBack manifest request bounded produced self instructions polygon capture guards
    issued initialTotals count_bounded prior inputs
  have same := Result.ok.inj (existingCall.symm.trans publicRun)
  subst existing
  exact ⟨_, publicRun, existingPost, law⟩

end Produced

/-- The public size branch forwards arbitrary loans through its actual refused variant. -/
theorem run_oversized_transport (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (oversized : 256 < instructions.val.length) :
    ∃ back,
      GuardedRun.run self instructions polygon capture guards =
        ok (.Refused self (.Size instructions.len), back, polygon, capture, guards) ∧
      back (.Refused self (.Size instructions.len)) = self ∧
      ∀ value, back (putOutcome (.Refused self (.Size instructions.len)) value) = putRun self value := by
  have large : instructions.len > MAX_INSTRUCTIONS := by
    simp only [MAX_INSTRUCTIONS]
    scalar_tac
  simp only [GuardedRun.run, large, ↓reduceIte]
  exact ⟨_, rfl, rfl, fun _ => rfl⟩

section PublicProduced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include produced

/-- Every public batch either retains the prior ledger at size refusal or runs the admitted loop. -/
theorem run_public_total_transport (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (issued : Fuel) (initialTotals : Totals)
    (prior : ChargedHistory staged manifest request issued self.pending self.fuel initialTotals)
    (counted : Accounting issued self.fuel initialTotals manifest)
    (admission : PublicRunAdmission manifest instructions self.fuel) :
    ∃ returned, GuardedRun.run self instructions polygon capture guards = ok returned ∧
      WrapperPost staged manifest request issued self ⟨polygon, capture, guards⟩ initialTotals returned ∧
      (let (outcome, back, _, _, _) := returned
       ∀ value, back (putOutcome outcome value) = putRun self value) := by
  by_cases small : instructions.val.length ≤ 256
  · obtain ⟨bounded, inputs⟩ := admission small
    exact run_total_transport owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
      manifest request bounded produced self instructions polygon capture guards issued initialTotals small prior inputs
  · obtain ⟨back, actual, custody, transport⟩ := run_oversized_transport self instructions polygon capture guards (by omega)
    exact ⟨_, actual, ⟨initialTotals, prior, counted, trivial,
      WorkBalance.refl ⟨polygon, capture, guards⟩ initialTotals, custody⟩, transport⟩

end PublicProduced

end Navier.Verification.GuardedRunExecution.LoanTransport
