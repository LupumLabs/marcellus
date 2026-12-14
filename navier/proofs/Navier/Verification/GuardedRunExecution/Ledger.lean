import Navier.Verification.GuardedRunExecution.Branches
import Navier.Verification.GuardedRunAccounting

/-! A branch certificate for one actual emitted iteration, extending the existing
charged history or Ready ledger at the actual returned owner and budgets. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result ControlFlow
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedRunAccounting

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The callbacks are the represented fields of the actual result. This relation
specifies dispatch and ledger changes; it does not assert callback correspondence. -/
inductive Dispatch (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (totals : Totals) : StepResult → Totals → Prop
  | batch (ended : count.val ≤ frame.instruction.val) (back : GuardedRunOutcome → Retained) :
      Dispatch instructions count frame totals
        (.done (.Pending ⟨frame.pending, frame.fuel⟩ .BatchEnded,
          frame.polygon, frame.capture, frame.guards, back)) totals
  | exhausted (active : frame.instruction.val < count.val)
      (empty : frame.fuel.remaining = 0#usize)
      (charged : Fuel.charge frame.fuel = ok (false, frame.fuel))
      (back : GuardedRunOutcome → Retained) :
      Dispatch instructions count frame totals
        (.done (.Pending ⟨frame.pending, frame.fuel⟩ (.FuelExhausted frame.instruction),
          frame.polygon, frame.capture, frame.guards, back)) totals
  | replaced (after : Fuel) (slabs : Slice PolygonSlab) (replaced : PendingGuardedDelay)
      (helperBack : AnalysisReturned → PendingGuardedDelay)
      (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (next : Std.Usize)
      (active : frame.instruction.val < count.val)
      (charged : Fuel.charge frame.fuel = ok (true, after))
      (selected : Array.index_usize instructions frame.instruction = ok (.ReplaceAnalysis slabs))
      (called : PendingGuardedDelay.replace_analysis frame.pending slabs frame.polygon frame.capture =
        ok (.Ok replaced, helperBack, polygon, capture))
      (added : frame.instruction + 1#usize = ok next)
      (successor : next.val = frame.instruction.val + 1) (inside : next.val ≤ count.val)
      (back : Callback) :
      Dispatch instructions count frame totals
        (.cont (Frame.encode { frame with back := back, polygon := polygon, capture := capture, pending := replaced, fuel := after, instruction := next }))
        (totals.afterReplacement (frame.polygon.remaining.val - polygon.remaining.val)
          (frame.capture.remaining.val - capture.remaining.val))
  | refused (after : Fuel) (slabs : Slice PolygonSlab) (refused : GuardedAnalysisRefusal)
      (helperBack : AnalysisReturned → PendingGuardedDelay)
      (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
      (active : frame.instruction.val < count.val)
      (charged : Fuel.charge frame.fuel = ok (true, after))
      (selected : Array.index_usize instructions frame.instruction = ok (.ReplaceAnalysis slabs))
      (called : PendingGuardedDelay.replace_analysis frame.pending slabs frame.polygon frame.capture =
        ok (.Err refused, helperBack, polygon, capture))
      (back : GuardedRunOutcome → Retained) :
      Dispatch instructions count frame totals
        (.done (.Refused ⟨refused.pending, after⟩ (.Analysis frame.instruction refused.error),
          polygon, capture, frame.guards, back))
        (totals.afterReplacement (frame.polygon.remaining.val - polygon.remaining.val)
          (frame.capture.remaining.val - capture.remaining.val))
  | resumed (after : Fuel) (resumed : PendingGuardedDelay)
      (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
      (next : Std.Usize) (active : frame.instruction.val < count.val)
      (charged : Fuel.charge frame.fuel = ok (true, after))
      (selected : Array.index_usize instructions frame.instruction = ok .Resume)
      (called : PendingGuardedDelay.resume frame.pending frame.guards =
        ok (.Pending resumed, helperBack, guards))
      (added : frame.instruction + 1#usize = ok next)
      (successor : next.val = frame.instruction.val + 1) (inside : next.val ≤ count.val)
      (back : Callback) :
      Dispatch instructions count frame totals
        (.cont (Frame.encode { frame with back := back, guards := guards, pending := resumed, fuel := after, instruction := next }))
        (totals.afterResume (frame.guards.remaining.val - guards.remaining.val))
  | ready (after : Fuel) (prepared : PreparedGuardedDelay)
      (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
      (active : frame.instruction.val < count.val)
      (charged : Fuel.charge frame.fuel = ok (true, after))
      (selected : Array.index_usize instructions frame.instruction = ok .Resume)
      (called : PendingGuardedDelay.resume frame.pending frame.guards =
        ok (.Ready prepared, helperBack, guards))
      (back : GuardedRunOutcome → Retained) :
      Dispatch instructions count frame totals
        (.done (.Ready prepared after, frame.polygon, frame.capture, guards, back))
        (totals.afterResume (frame.guards.remaining.val - guards.remaining.val))

/-- The equation binds all represented fields, including the returned callback,
to the exact generated body. Callback semantics remain a separate obligation. -/
structure Step (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (totals : Totals)
    (returned : StepResult) (afterTotals : Totals) : Prop where
  actual : body instructions count frame = ok returned
  dispatch : Dispatch instructions count frame totals returned afterTotals

/-- This reuses the cumulative ledger; it does not introduce another work model. -/
def LedgerAt (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) (totals : Totals) : StepResult → Prop
  | .cont fields => ChargedHistory staged manifest request issued
      (Frame.decode fields).pending (Frame.decode fields).fuel totals
  | .done (.Ready prepared fuel, _, _, _, _) => ReadyLedger staged manifest request issued prepared fuel totals
  | .done (.Pending run _, _, _, _, _) => ChargedHistory staged manifest request issued run.pending run.fuel totals
  | .done (.Refused run _, _, _, _, _) => ChargedHistory staged manifest request issued run.pending run.fuel totals

def returnedFuel : StepResult → Fuel
  | .cont fields => (Frame.decode fields).fuel
  | .done (.Ready _ fuel, _, _, _, _) => fuel
  | .done (.Pending run _, _, _, _, _) => run.fuel
  | .done (.Refused run _, _, _, _, _) => run.fuel

def ReadyEvidenceAt (staged : StagedEpisodeDelay) (manifest : Manifest) : StepResult → Prop
  | .done (.Ready prepared _, _, _, _, _) =>
      Nonempty (Navier.Verification.GuardedContinuationInvariant.ReadyEvidence staged manifest prepared)
  | _ => True

theorem Step.ledger_extension (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (totals afterTotals : Totals) (returned : StepResult)
    (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest) (issued : Fuel)
    (prior : ChargedHistory staged manifest request issued frame.pending frame.fuel totals)
    (step : Step instructions count frame totals returned afterTotals) :
    LedgerAt staged manifest request issued afterTotals returned := by
  cases step.dispatch with
  | batch ended back => exact prior
  | exhausted active empty charged back => exact prior
  | replaced after slabs replaced helperBack polygon capture next active charged selected called added successor inside back =>
    exact ChargedHistory.replacement frame.pending replaced frame.fuel after totals slabs
      frame.polygon polygon frame.capture capture helperBack prior charged called
  | refused after slabs refused helperBack polygon capture active charged selected called back =>
    exact ChargedHistory.refusal frame.pending refused frame.fuel after totals slabs
      frame.polygon polygon frame.capture capture helperBack prior charged called
  | resumed after resumed helperBack guards next active charged selected called added successor inside back =>
    exact ChargedHistory.resume frame.pending resumed frame.fuel after totals frame.guards guards
      helperBack prior charged called
  | ready after prepared helperBack guards active charged selected called back =>
    exact ReadyLedger.ready frame.pending prepared frame.fuel after totals frame.guards guards
      helperBack prior charged called

/-- Continuation advances exactly once and stays within the admitted count. -/
theorem Step.successor_index (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (totals afterTotals : Totals) (fields : LoopFields)
    (step : Step instructions count frame totals (.cont fields) afterTotals) :
    (Frame.decode fields).instruction.val = frame.instruction.val + 1 ∧
      (Frame.decode fields).instruction.val ≤ count.val := by
  cases step.dispatch with
  | replaced after slabs replaced helperBack polygon capture next active charged selected called added successor inside back =>
    exact ⟨successor, inside⟩
  | resumed after resumed helperBack guards next active charged selected called added successor inside back =>
    exact ⟨successor, inside⟩

end Navier.Verification.GuardedRunExecution
