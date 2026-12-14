import Navier.Verification.GuardedRunExecution.Custody

/-! Views and conservation laws for the exact loop's retained work budgets.
The existing Totals/ChargedHistory remain the cumulative work ledger. -/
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

structure Budgets where
  polygon : PolygonBudget
  capture : PolygonCaptureBudget
  guards : CellGuardBudget

def Frame.budgets (frame : Frame) : Budgets := ⟨frame.polygon, frame.capture, frame.guards⟩

def returnedBudgets : StepResult → Budgets
  | .cont fields => (Frame.decode fields).budgets
  | .done (_, polygon, capture, guards, _) => ⟨polygon, capture, guards⟩

/-- Balance equations telescope actual budget returns and the existing ledger. -/
structure WorkBalance (before : Budgets) (prior : Totals)
    (after : Budgets) (totals : Totals) : Prop where
  polygon_mono : after.polygon.remaining.val ≤ before.polygon.remaining.val
  polygon : after.polygon.remaining.val + totals.polygon = before.polygon.remaining.val + prior.polygon
  capture_mono : after.capture.remaining.val ≤ before.capture.remaining.val
  capture : after.capture.remaining.val + totals.capture = before.capture.remaining.val + prior.capture
  guards_mono : after.guards.remaining.val ≤ before.guards.remaining.val
  guards : after.guards.remaining.val + totals.guards = before.guards.remaining.val + prior.guards

theorem WorkBalance.refl (budgets : Budgets) (totals : Totals) :
    WorkBalance budgets totals budgets totals :=
  ⟨Nat.le_refl _, rfl, Nat.le_refl _, rfl, Nat.le_refl _, rfl⟩

theorem WorkBalance.trans (before middle after : Budgets) (prior between final : Totals)
    (first : WorkBalance before prior middle between)
    (second : WorkBalance middle between after final) :
    WorkBalance before prior after final := by
  rcases first with ⟨p₁, p₂, c₁, c₂, g₁, g₂⟩
  rcases second with ⟨p₃, p₄, c₃, c₄, g₃, g₄⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem replacement_balance (frame : Frame) (totals : Totals)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (polygon_mono : polygon.remaining.val ≤ frame.polygon.remaining.val)
    (capture_mono : capture.remaining.val ≤ frame.capture.remaining.val) :
    WorkBalance frame.budgets totals ⟨polygon, capture, frame.guards⟩
      (totals.afterReplacement (frame.polygon.remaining.val - polygon.remaining.val)
        (frame.capture.remaining.val - capture.remaining.val)) := by
  constructor <;> simp only [Frame.budgets, Totals.afterReplacement] <;> omega

private theorem resume_balance (frame : Frame) (totals : Totals) (guards : CellGuardBudget)
    (guards_mono : guards.remaining.val ≤ frame.guards.remaining.val) :
    WorkBalance frame.budgets totals ⟨frame.polygon, frame.capture, guards⟩
      (totals.afterResume (frame.guards.remaining.val - guards.remaining.val)) := by
  constructor <;> simp only [Frame.budgets, Totals.afterResume] <;> omega

theorem Step.continue_debit (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (totals afterTotals : Totals) (fields : LoopFields)
    (step : Step instructions count frame totals (.cont fields) afterTotals) :
    (Frame.decode fields).fuel.remaining.val + 1 = frame.fuel.remaining.val := by
  cases step.dispatch with
  | replaced after slabs replaced helperBack polygon capture next active charged selected called added successor inside back =>
    exact Navier.Verification.GuardedRun.charge_accounting frame.fuel after true charged
  | resumed after resumed helperBack guards next active charged selected called added successor inside back =>
    exact Navier.Verification.GuardedRun.charge_accounting frame.fuel after true charged

/-- The wrapper is only an application of the actual generated loop. -/
def runLoop (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) : Result DoneFields :=
  GuardedRun.run_admitted_loop frame.back instructions count frame.polygon frame.capture frame.guards
    frame.pending.staged.prepared.prepared.state frame.pending.staged.prepared.prepared.remaining
    frame.pending.staged.prepared.prepared.candidate frame.pending.staged.prepared.prepared.acceptance
    frame.pending.staged.prepared.assessment frame.pending.staged.radius frame.pending.staged.elapsed
    frame.pending.staged.ordinal frame.pending.staged.packet frame.pending.staged.next
    frame.pending.staged.source frame.pending.staged.snapshot frame.pending.manifest frame.pending.request
    frame.pending.phase frame.fuel frame.instruction

/-- This is the actual Aeneas loop over the exact emitted body, definitionally. -/
theorem runLoop_flattened (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) :
    runLoop instructions count frame =
      loop (fun fields => body instructions count (Frame.decode fields)) frame.encode := rfl

theorem runLoop_done (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (returned : DoneFields)
    (actual : body instructions count frame = ok (.done returned)) :
    runLoop instructions count frame = ok returned := by
  rw [runLoop_flattened, loop]
  simp only [Frame.decode_encode, actual]

theorem runLoop_cont (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame next : Frame) (returned : DoneFields)
    (actual : body instructions count frame = ok (.cont next.encode))
    (tail : runLoop instructions count next = ok returned) :
    runLoop instructions count frame = ok returned := by
  rw [runLoop_flattened, loop]
  simp only [Frame.decode_encode, actual]
  exact (runLoop_flattened instructions count next).symm.trans tail

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

theorem Step.work_balance (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (issued : Fuel) (totals afterTotals : Totals)
    (returned : StepResult)
    (prior : ChargedHistory staged manifest request issued frame.pending frame.fuel totals)
    (step : Step instructions count frame totals returned afterTotals) :
    WorkBalance frame.budgets totals (returnedBudgets returned) afterTotals := by
  have valid := history_invariant owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
    manifest request frame.pending bounded produced
    (provenance staged manifest request issued frame.fuel frame.pending totals prior)
  cases step.dispatch with
  | batch ended back => exact WorkBalance.refl frame.budgets totals
  | exhausted active empty charged back => exact WorkBalance.refl frame.budgets totals
  | replaced after slabs replaced helperBack polygon capture next active charged selected called added successor inside back =>
    have work := Navier.Verification.GuardedRunWorkAccounting.replacement_work_bound frame.pending
      slabs frame.polygon polygon frame.capture capture (.Ok replaced) helperBack called
    exact replacement_balance frame totals polygon capture work.1 work.2.2.1
  | refused after slabs refused helperBack polygon capture active charged selected called back =>
    have work := Navier.Verification.GuardedRunWorkAccounting.replacement_work_bound frame.pending
      slabs frame.polygon polygon frame.capture capture (.Err refused) helperBack called
    exact replacement_balance frame totals polygon capture work.1 work.2.2.1
  | resumed after resumed helperBack guards next active charged selected called added successor inside back =>
    have work := Navier.Verification.GuardedRunWorkAccounting.resume_work_bound staged manifest request
      frame.pending frame.guards guards (.Pending resumed) helperBack valid called
    exact resume_balance frame totals guards work.1
  | ready after prepared helperBack guards active charged selected called back =>
    have work := Navier.Verification.GuardedRunWorkAccounting.resume_work_bound staged manifest request
      frame.pending frame.guards guards (.Ready prepared) helperBack valid called
    exact resume_balance frame totals guards work.1

end Produced

end Navier.Verification.GuardedRunExecution
