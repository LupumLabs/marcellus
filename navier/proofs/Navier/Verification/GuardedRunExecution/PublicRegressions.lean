import Navier.Verification.GuardedRunExecution.Public
import Navier.Verification.GuardedRunExecution.LoopRegressions

/-! Public boundary, borrowed payload, and early-stop equations. -/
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

theorem copy_boundary_0 (instructions : Slice GuardedRunInstruction)
    (empty : instructions.val.length = 0) :
    copy_instructions instructions 0#usize = ok (Array.repeat 256#usize GuardedRunInstruction.Resume) := by
  obtain ⟨array, actual, contents⟩ := copy_instructions_total instructions 0#usize empty.symm (by decide)
  have arrayEq : array = Array.repeat 256#usize GuardedRunInstruction.Resume := by
    apply Subtype.ext
    have nil : instructions.val = [] := List.length_eq_zero_iff.mp empty
    simpa only [nil, List.nil_append, Array.repeat_val,
      show (0#usize).val = 0 from rfl, Nat.sub_zero,
      show (256#usize).val = 256 from rfl] using contents
  exact arrayEq ▸ actual

theorem copy_boundary_256 (instructions : Slice GuardedRunInstruction)
    (full : instructions.val.length = 256) :
    ∃ array, copy_instructions instructions 256#usize = ok array ∧ array.val = instructions.val := by
  obtain ⟨array, actual, contents⟩ := copy_instructions_total instructions 256#usize full.symm (by decide)
  exact ⟨array, actual, by simpa only [show (256#usize).val = 256 from rfl,
    Nat.sub_self, List.replicate_zero, List.append_nil] using contents⟩

theorem copied_resume (instructions : Slice GuardedRunInstruction)
    (array : Array GuardedRunInstruction 256#usize) (index : Std.Usize)
    (bounded : instructions.val.length ≤ 256) (inside : index.val < instructions.val.length)
    (copied : copy_instructions instructions instructions.len = ok array)
    (selected : Slice.index_usize instructions index = ok .Resume) :
    Array.index_usize array index = ok .Resume := by
  rw [copied_index instructions instructions.len array rfl bounded copied index inside]
  exact selected

/-- Borrowed slab payloads are copied by exact equality without a validity premise. -/
theorem copied_borrowed_slabs (instructions : Slice GuardedRunInstruction)
    (array : Array GuardedRunInstruction 256#usize) (index : Std.Usize) (slabs : Slice PolygonSlab)
    (bounded : instructions.val.length ≤ 256) (inside : index.val < instructions.val.length)
    (copied : copy_instructions instructions instructions.len = ok array)
    (selected : Slice.index_usize instructions index = ok (.ReplaceAnalysis slabs)) :
    Array.index_usize array index = ok (.ReplaceAnalysis slabs) := by
  rw [copied_index instructions instructions.len array rfl bounded copied index inside]
  exact selected

theorem run_empty_batch (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (empty : instructions.val.length = 0) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (.Pending self .BatchEnded, back, polygon, capture, guards) ∧
      back (.Pending self .BatchEnded) = self := by
  have count : instructions.len = 0#usize := by scalar_tac
  have copied := copy_boundary_0 instructions empty
  rw [← count] at copied
  obtain ⟨back, actual, custody⟩ := run_admitted_empty_batch self
    (Array.repeat 256#usize GuardedRunInstruction.Resume) polygon capture guards
  rw [← count] at actual
  exact run_from_admitted self instructions _ polygon polygon capture capture guards guards
    (.Pending self .BatchEnded) back (by omega) copied actual custody

theorem run_zero_fuel (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (bounded : instructions.val.length ≤ 256) (active : 0 < instructions.val.length)
    (empty : self.fuel.remaining = 0#usize) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (.Pending self (.FuelExhausted 0#usize), back, polygon, capture, guards) ∧
      back (.Pending self (.FuelExhausted 0#usize)) = self := by
  obtain ⟨array, copied, contents⟩ := copy_instructions_total instructions instructions.len rfl bounded
  obtain ⟨back, actual, custody⟩ := run_admitted_zero_fuel self array instructions.len
    polygon capture guards active empty
  exact run_from_admitted self instructions array polygon polygon capture capture guards guards
    (.Pending self (.FuelExhausted 0#usize)) back bounded copied actual custody

theorem run_boundary_256 (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (full : instructions.val.length = 256) (empty : self.fuel.remaining = 0#usize) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (.Pending self (.FuelExhausted 0#usize), back, polygon, capture, guards) ∧
      back (.Pending self (.FuelExhausted 0#usize)) = self :=
  run_zero_fuel self instructions polygon capture guards (by omega) (by omega) empty

theorem run_boundary_257 (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (oversized : instructions.val.length = 257) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (.Refused self (.Size 257#usize), back, polygon, capture, guards) ∧
      back (.Refused self (.Size 257#usize)) = self := by
  have count : instructions.len = 257#usize := by scalar_tac
  simpa only [count] using run_oversized self instructions polygon capture guards (by omega)

/-- Ready at the first instruction imposes no admission of the bypassed tail. -/
theorem run_early_ready (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards afterGuards : CellGuardBudget)
    (after : Fuel) (prepared : PreparedGuardedDelay)
    (helperBack : GuardedDelayProgress → PendingGuardedDelay)
    (bounded : instructions.val.length ≤ 256) (active : 0 < instructions.val.length)
    (charged : Fuel.charge self.fuel = ok (true, after))
    (selected : Slice.index_usize instructions 0#usize = ok .Resume)
    (called : PendingGuardedDelay.resume self.pending guards = ok (.Ready prepared, helperBack, afterGuards)) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (.Ready prepared after, back, polygon, capture, afterGuards) ∧
      back (.Ready prepared after) = self := by
  obtain ⟨array, copied, contents⟩ := copy_instructions_total instructions instructions.len rfl bounded
  have arraySelected := copied_resume instructions array 0#usize bounded active copied selected
  obtain ⟨back, actual, custody⟩ := loop_early_ready array instructions.len
    (runFrame self polygon capture guards) after prepared helperBack afterGuards active charged arraySelected called
  exact run_from_loop self instructions array polygon polygon capture capture guards afterGuards
    (.Ready prepared after) back bounded copied actual custody

/-- A first replacement refusal imposes no admission of the bypassed tail. -/
theorem run_early_refusal (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards : CellGuardBudget) (after : Fuel) (slabs : Slice PolygonSlab)
    (refused : GuardedAnalysisRefusal) (helperBack : AnalysisReturned → PendingGuardedDelay)
    (bounded : instructions.val.length ≤ 256) (active : 0 < instructions.val.length)
    (charged : Fuel.charge self.fuel = ok (true, after))
    (selected : Slice.index_usize instructions 0#usize = ok (.ReplaceAnalysis slabs))
    (called : PendingGuardedDelay.replace_analysis self.pending slabs polygon capture =
      ok (.Err refused, helperBack, afterPolygon, afterCapture)) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (.Refused ⟨refused.pending, after⟩ (.Analysis 0#usize refused.error), back,
        afterPolygon, afterCapture, guards) ∧
      back (.Refused ⟨refused.pending, after⟩ (.Analysis 0#usize refused.error)) = self := by
  obtain ⟨array, copied, contents⟩ := copy_instructions_total instructions instructions.len rfl bounded
  have arraySelected := copied_borrowed_slabs instructions array 0#usize slabs bounded active copied selected
  obtain ⟨back, actual, custody⟩ := loop_early_refusal array instructions.len
    (runFrame self polygon capture guards) after slabs refused helperBack afterPolygon afterCapture
    active charged arraySelected called
  exact run_from_loop self instructions array polygon afterPolygon capture afterCapture guards guards
    (.Refused ⟨refused.pending, after⟩ (.Analysis 0#usize refused.error)) back bounded copied actual custody

/-- A real continuing step may precede Ready while the remaining tail is bypassed. -/
theorem run_resume_then_early_ready (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (guards firstGuards lastGuards : CellGuardBudget) (firstFuel lastFuel : Fuel)
    (resumed : PendingGuardedDelay) (prepared : PreparedGuardedDelay)
    (firstBack lastBack : GuardedDelayProgress → PendingGuardedDelay)
    (bounded : instructions.val.length ≤ 256) (active : 1 < instructions.val.length)
    (firstCharge : Fuel.charge self.fuel = ok (true, firstFuel))
    (firstSelected : Slice.index_usize instructions 0#usize = ok .Resume)
    (firstCall : PendingGuardedDelay.resume self.pending guards = ok (.Pending resumed, firstBack, firstGuards))
    (lastCharge : Fuel.charge firstFuel = ok (true, lastFuel))
    (lastSelected : Slice.index_usize instructions 1#usize = ok .Resume)
    (lastCall : PendingGuardedDelay.resume resumed firstGuards = ok (.Ready prepared, lastBack, lastGuards)) :
    ∃ back, GuardedRun.run self instructions polygon capture guards =
      ok (.Ready prepared lastFuel, back, polygon, capture, lastGuards) ∧
      back (.Ready prepared lastFuel) = self := by
  obtain ⟨array, copied, contents⟩ := copy_instructions_total instructions instructions.len rfl bounded
  let frame := runFrame self polygon capture guards
  have firstActive : frame.instruction.val < instructions.len.val := by
    change (0#usize).val < instructions.val.length
    scalar_tac
  have firstRead := copied_resume instructions array 0#usize bounded (by scalar_tac) copied firstSelected
  obtain ⟨_, next, _, added, successor, inside⟩ :=
    active_index_and_successor array instructions.len frame.instruction bounded firstActive
  have nextEq : next = 1#usize := by
    change next.val = frame.instruction.val + 1 at successor
    simp only [frame, runFrame] at successor
    scalar_tac
  subst next
  obtain ⟨nextBack, firstActual⟩ := resume_pending array instructions.len frame firstFuel resumed
    firstBack firstGuards 1#usize firstActive firstCharge firstRead firstCall added
  let nextFrame : Frame :=
    { frame with back := nextBack, pending := resumed, fuel := firstFuel, instruction := 1#usize, guards := firstGuards }
  have firstStep : Step array instructions.len frame {} (.cont nextFrame.encode)
      (({} : Totals).afterResume (guards.remaining.val - firstGuards.remaining.val)) :=
    ⟨firstActual, .resumed firstFuel resumed firstBack firstGuards 1#usize firstActive
      firstCharge firstRead firstCall added successor inside nextBack⟩
  have lastRead := copied_resume instructions array 1#usize bounded active copied lastSelected
  obtain ⟨loopBack, tail, custody⟩ := loop_early_ready array instructions.len nextFrame lastFuel
    prepared lastBack lastGuards active lastCharge lastRead lastCall
  have actual := runLoop_cont array instructions.len frame nextFrame _ firstActual tail
  have restored := custody.trans (Step.callback_custody array instructions.len frame {} _ _ firstStep)
  exact run_from_loop self instructions array polygon polygon capture capture guards lastGuards
    (.Ready prepared lastFuel) loopBack bounded copied actual restored

/-- A NeedsAnalysis resume charges once, stutters, and returns the original pending owner. -/
theorem run_paid_stutter (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (single : instructions.val = [.Resume]) (phase : self.pending.phase = .NeedsAnalysis)
    (nonempty : self.fuel.remaining ≠ 0#usize)
    (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) (totals : Totals)
    (prior : ChargedHistory staged manifest request issued self.pending self.fuel totals) :
    ∃ after back, GuardedRun.run self instructions polygon capture guards =
      ok (.Pending ⟨self.pending, after⟩ .BatchEnded, back, polygon, capture, guards) ∧
      ChargedHistory staged manifest request issued self.pending after (totals.afterResume 0) ∧
      after.remaining.val + 1 = self.fuel.remaining.val ∧
      back (.Pending ⟨self.pending, after⟩ .BatchEnded) = self := by
  have count : instructions.len = 1#usize := by simp only [Slice.len, single]; rfl
  have bounded : instructions.val.length ≤ 256 := by rw [single]; decide
  obtain ⟨array, copied, contents⟩ := copy_instructions_total instructions instructions.len rfl bounded
  have arrayEq : array = Array.repeat 256#usize GuardedRunInstruction.Resume := by
    apply Subtype.ext
    rw [contents]
    simp only [single, count, Array.repeat_val]
    rfl
  subst array
  obtain ⟨after, loopBack, actual, extended, debit, custody⟩ := loop_paid_stutter
    (runFrame self polygon capture guards) rfl phase nonempty staged manifest request issued totals prior
  rw [← count] at actual
  obtain ⟨back, publicRun, restored⟩ := run_from_loop self instructions _ polygon polygon capture capture
    guards guards (.Pending ⟨self.pending, after⟩ .BatchEnded) loopBack bounded copied actual custody
  exact ⟨after, back, publicRun, extended, debit, restored⟩

/-- Slot 255 preserves its selected value before the accepted final-slot loop theorem runs. -/
theorem copied_last_valid_index_255 (instructions : Slice GuardedRunInstruction)
    (array : Array GuardedRunInstruction 256#usize) (frame : Frame)
    (after : Fuel) (resumed : PendingGuardedDelay)
    (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
    (full : instructions.val.length = 256)
    (copied : copy_instructions instructions instructions.len = ok array)
    (at_last : frame.instruction = 255#usize)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Slice.index_usize instructions 255#usize = ok .Resume)
    (called : PendingGuardedDelay.resume frame.pending frame.guards = ok (.Pending resumed, helperBack, guards)) :
    ∃ back, runLoop array 256#usize frame =
      ok (.Pending ⟨resumed, after⟩ .BatchEnded, frame.polygon, frame.capture, guards, back) ∧
      back (.Pending ⟨resumed, after⟩ .BatchEnded) = frame.retainedCallback := by
  have arraySelected : Array.index_usize array frame.instruction = ok .Resume := by
    rw [at_last]
    exact copied_resume instructions array 255#usize (by omega) (by rw [full]; decide) copied selected
  exact loop_last_valid_index_255 array frame after resumed helperBack guards at_last charged arraySelected called

end Navier.Verification.GuardedRunExecution
