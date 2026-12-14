import Navier.Verification.GuardedRunExecution.Wrapper

/-! Named boundary and early-stop equations for the actual generated loop and
wrapper. Immediate stops require no admission of bypassed instructions. -/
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
set_option maxHeartbeats 3000000

theorem loop_batch_ended (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (ended : count.val ≤ frame.instruction.val) :
    ∃ back,
      runLoop instructions count frame = ok
        (.Pending ⟨frame.pending, frame.fuel⟩ .BatchEnded, frame.polygon, frame.capture, frame.guards, back) ∧
      back (.Pending ⟨frame.pending, frame.fuel⟩ .BatchEnded) = frame.retainedCallback := by
  obtain ⟨back, actual⟩ := batch_ended instructions count frame ended
  have step : Step instructions count frame {} _ {} := ⟨actual, .batch ended back⟩
  exact ⟨back, runLoop_done instructions count frame _ actual,
    Step.callback_custody instructions count frame {} {} _ step⟩

theorem loop_empty_batch (instructions : Array GuardedRunInstruction 256#usize) (frame : Frame) :
    ∃ back,
      runLoop instructions 0#usize frame = ok
        (.Pending ⟨frame.pending, frame.fuel⟩ .BatchEnded, frame.polygon, frame.capture, frame.guards, back) ∧
      back (.Pending ⟨frame.pending, frame.fuel⟩ .BatchEnded) = frame.retainedCallback :=
  loop_batch_ended instructions 0#usize frame (by scalar_tac)

theorem loop_zero_fuel (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (active : frame.instruction.val < count.val)
    (empty : frame.fuel.remaining = 0#usize) :
    ∃ back,
      runLoop instructions count frame = ok
        (.Pending ⟨frame.pending, frame.fuel⟩ (.FuelExhausted frame.instruction),
          frame.polygon, frame.capture, frame.guards, back) ∧
      back (.Pending ⟨frame.pending, frame.fuel⟩ (.FuelExhausted frame.instruction)) = frame.retainedCallback := by
  have charged := Navier.Verification.GuardedRun.charge_exhausted frame.fuel empty
  obtain ⟨back, actual⟩ := fuel_exhausted instructions count frame frame.fuel active charged
  have step : Step instructions count frame {} _ {} := ⟨actual, .exhausted active empty charged back⟩
  exact ⟨back, runLoop_done instructions count frame _ actual,
    Step.callback_custody instructions count frame {} {} _ step⟩

theorem loop_early_ready (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (after : Fuel) (prepared : PreparedGuardedDelay)
    (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
    (active : frame.instruction.val < count.val)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok .Resume)
    (called : PendingGuardedDelay.resume frame.pending frame.guards = ok (.Ready prepared, helperBack, guards)) :
    ∃ back,
      runLoop instructions count frame = ok (.Ready prepared after, frame.polygon, frame.capture, guards, back) ∧
      back (.Ready prepared after) = frame.retainedCallback := by
  obtain ⟨back, actual⟩ := resume_ready instructions count frame after prepared helperBack guards
    active charged selected called
  have step : Step instructions count frame {} _
      (({} : Totals).afterResume (frame.guards.remaining.val - guards.remaining.val)) :=
    ⟨actual, .ready after prepared helperBack guards active charged selected called back⟩
  exact ⟨back, runLoop_done instructions count frame _ actual,
    Step.callback_custody instructions count frame {} _ _ step⟩

theorem loop_early_refusal (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (after : Fuel) (slabs : Slice PolygonSlab)
    (refused : GuardedAnalysisRefusal) (helperBack : AnalysisReturned → PendingGuardedDelay)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (active : frame.instruction.val < count.val)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok (.ReplaceAnalysis slabs))
    (called : PendingGuardedDelay.replace_analysis frame.pending slabs frame.polygon frame.capture =
      ok (.Err refused, helperBack, polygon, capture)) :
    ∃ back,
      runLoop instructions count frame = ok
        (.Refused ⟨refused.pending, after⟩ (.Analysis frame.instruction refused.error),
          polygon, capture, frame.guards, back) ∧
      back (.Refused ⟨refused.pending, after⟩ (.Analysis frame.instruction refused.error)) = frame.retainedCallback := by
  obtain ⟨back, actual⟩ := replace_refusal instructions count frame after slabs refused helperBack
    polygon capture active charged selected called
  have step : Step instructions count frame {} _
      (({} : Totals).afterReplacement (frame.polygon.remaining.val - polygon.remaining.val)
        (frame.capture.remaining.val - capture.remaining.val)) :=
    ⟨actual, .refused after slabs refused helperBack polygon capture active charged selected called back⟩
  exact ⟨back, runLoop_done instructions count frame _ actual,
    Step.callback_custody instructions count frame {} _ _ step⟩

theorem loop_resume_pending_last (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (frame : Frame) (after : Fuel) (resumed : PendingGuardedDelay)
    (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
    (count_bounded : count.val ≤ 256) (last : frame.instruction.val + 1 = count.val)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok .Resume)
    (called : PendingGuardedDelay.resume frame.pending frame.guards = ok (.Pending resumed, helperBack, guards)) :
    ∃ back,
      runLoop instructions count frame = ok
        (.Pending ⟨resumed, after⟩ .BatchEnded, frame.polygon, frame.capture, guards, back) ∧
      back (.Pending ⟨resumed, after⟩ .BatchEnded) = frame.retainedCallback := by
  have active : frame.instruction.val < count.val := by omega
  obtain ⟨_, next, _, added, successor, inside⟩ :=
    active_index_and_successor instructions count frame.instruction count_bounded active
  have same : next = count := by scalar_tac
  subst next
  obtain ⟨nextBack, actual⟩ := resume_pending instructions count frame after resumed helperBack guards
    count active charged selected called added
  let nextFrame : Frame :=
    { frame with back := nextBack, pending := resumed, fuel := after, instruction := count, guards := guards }
  have step : Step instructions count frame {} (.cont nextFrame.encode)
      (({} : Totals).afterResume (frame.guards.remaining.val - guards.remaining.val)) :=
    ⟨actual, .resumed after resumed helperBack guards count active charged selected called added successor inside nextBack⟩
  obtain ⟨back, tail, custody⟩ := loop_batch_ended instructions count nextFrame (Nat.le_refl _)
  exact ⟨back, runLoop_cont instructions count frame nextFrame _ actual tail,
    custody.trans (Step.callback_custody instructions count frame {} _ _ step)⟩

/-- Index 255 reads the final physical slot, advances safely to 256, then exits
before any index-256 read. -/
theorem loop_last_valid_index_255 (instructions : Array GuardedRunInstruction 256#usize)
    (frame : Frame) (after : Fuel) (resumed : PendingGuardedDelay)
    (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
    (at_last : frame.instruction = 255#usize)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok .Resume)
    (called : PendingGuardedDelay.resume frame.pending frame.guards = ok (.Pending resumed, helperBack, guards)) :
    ∃ back,
      runLoop instructions 256#usize frame = ok
        (.Pending ⟨resumed, after⟩ .BatchEnded, frame.polygon, frame.capture, guards, back) ∧
      back (.Pending ⟨resumed, after⟩ .BatchEnded) = frame.retainedCallback := by
  exact loop_resume_pending_last instructions 256#usize frame after resumed helperBack guards
    (by decide) (by rw [at_last]; rfl) charged selected called

theorem resume_needs_analysis_total (pending : PendingGuardedDelay) (guards : CellGuardBudget)
    (phase : pending.phase = .NeedsAnalysis) :
    ∃ back, PendingGuardedDelay.resume pending guards = ok (.Pending pending, back, guards) := by
  simp only [PendingGuardedDelay.resume, phase]
  exact ⟨_, rfl⟩

/-- A real NeedsAnalysis stutter consumes one fuel/call, returns all work budgets
unchanged, and extends the existing charged history with a zero-work resume. -/
theorem loop_paid_stutter (frame : Frame) (at_zero : frame.instruction = 0#usize)
    (phase : frame.pending.phase = .NeedsAnalysis) (nonempty : frame.fuel.remaining ≠ 0#usize)
    (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) (totals : Totals)
    (prior : ChargedHistory staged manifest request issued frame.pending frame.fuel totals) :
    ∃ after back,
      runLoop (Array.repeat 256#usize GuardedRunInstruction.Resume) 1#usize frame = ok
        (.Pending ⟨frame.pending, after⟩ .BatchEnded, frame.polygon, frame.capture, frame.guards, back) ∧
      ChargedHistory staged manifest request issued frame.pending after (totals.afterResume 0) ∧
      after.remaining.val + 1 = frame.fuel.remaining.val ∧
      back (.Pending ⟨frame.pending, after⟩ .BatchEnded) = frame.retainedCallback := by
  obtain ⟨after, charged, debit⟩ := Navier.Verification.GuardedRun.charge_positive frame.fuel nonempty
  obtain ⟨helperBack, called⟩ := resume_needs_analysis_total frame.pending frame.guards phase
  have selected : Array.index_usize (Array.repeat 256#usize GuardedRunInstruction.Resume)
      frame.instruction = ok .Resume := by rw [at_zero]; rfl
  obtain ⟨back, actual, custody⟩ := loop_resume_pending_last
    (Array.repeat 256#usize GuardedRunInstruction.Resume) 1#usize frame after frame.pending helperBack
    frame.guards (by decide) (by rw [at_zero]; rfl) charged selected called
  have extended := ChargedHistory.resume frame.pending frame.pending frame.fuel after totals frame.guards
    frame.guards helperBack prior charged called
  exact ⟨after, back, actual, by simpa only [Nat.sub_self] using extended, debit, custody⟩

theorem run_admitted_empty_batch (self : GuardedRun)
    (instructions : Array GuardedRunInstruction 256#usize)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget) :
    ∃ back,
      GuardedRun.run_admitted self instructions 0#usize polygon capture guards =
        ok (.Pending self .BatchEnded, back, polygon, capture, guards) ∧
      back (.Pending self .BatchEnded) = self := by
  obtain ⟨loopBack, actual, custody⟩ := loop_empty_batch instructions (runFrame self polygon capture guards)
  exact run_admitted_from_loop self instructions 0#usize polygon polygon capture capture guards guards
    (.Pending self .BatchEnded) loopBack actual custody

theorem run_admitted_zero_fuel (self : GuardedRun)
    (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (active : 0 < count.val) (empty : self.fuel.remaining = 0#usize) :
    ∃ back,
      GuardedRun.run_admitted self instructions count polygon capture guards =
        ok (.Pending self (.FuelExhausted 0#usize), back, polygon, capture, guards) ∧
      back (.Pending self (.FuelExhausted 0#usize)) = self := by
  obtain ⟨loopBack, actual, custody⟩ := loop_zero_fuel instructions count (runFrame self polygon capture guards)
    active empty
  exact run_admitted_from_loop self instructions count polygon polygon capture capture guards guards
    (.Pending self (.FuelExhausted 0#usize)) loopBack actual custody

end Navier.Verification.GuardedRunExecution
