import Navier.Verification.GuardedRunExecution.View

/-! Equations for the actual generated body, retaining its returned callback.
No semantic correspondence for those callbacks is assumed or proved here. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result ControlFlow
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem batch_ended (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (ended : count.val ≤ frame.instruction.val) :
    ∃ back, body instructions count frame = ok (.done
      (.Pending ⟨frame.pending, frame.fuel⟩ .BatchEnded,
        frame.polygon, frame.capture, frame.guards, back)) := by
  have stop : frame.instruction ≥ count := by scalar_tac
  simp only [body, GuardedRun.run_admitted_loop.body, if_pos stop]
  exact ⟨_, rfl⟩

theorem fuel_exhausted (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (after : Fuel) (active : frame.instruction.val < count.val)
    (charged : Fuel.charge frame.fuel = ok (false, after)) :
    ∃ back, body instructions count frame = ok (.done
      (.Pending ⟨frame.pending, after⟩ (.FuelExhausted frame.instruction),
        frame.polygon, frame.capture, frame.guards, back)) := by
  have stop : ¬ frame.instruction ≥ count := by scalar_tac
  simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop,
    charged, bind_tc_ok]
  exact ⟨_, rfl⟩

theorem replace_success (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (after : Fuel) (slabs : Slice PolygonSlab)
    (replaced : PendingGuardedDelay) (helperBack :
      core.result.Result PendingGuardedDelay GuardedAnalysisRefusal → PendingGuardedDelay)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (next : Std.Usize)
    (active : frame.instruction.val < count.val)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok (.ReplaceAnalysis slabs))
    (called : PendingGuardedDelay.replace_analysis frame.pending slabs frame.polygon frame.capture =
      ok (.Ok replaced, helperBack, polygon, capture))
    (added : frame.instruction + 1#usize = ok next) :
    ∃ back, body instructions count frame = ok (.cont (Frame.encode
      { frame with back := back, polygon := polygon, capture := capture, pending := replaced, fuel := after, instruction := next })) := by
  have stop : ¬ frame.instruction ≥ count := by scalar_tac
  simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop,
    charged, bind_tc_ok, selected, called, added]
  exact ⟨_, rfl⟩

theorem replace_refusal (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (after : Fuel) (slabs : Slice PolygonSlab)
    (refused : GuardedAnalysisRefusal) (helperBack :
      core.result.Result PendingGuardedDelay GuardedAnalysisRefusal → PendingGuardedDelay)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (active : frame.instruction.val < count.val)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok (.ReplaceAnalysis slabs))
    (called : PendingGuardedDelay.replace_analysis frame.pending slabs frame.polygon frame.capture =
      ok (.Err refused, helperBack, polygon, capture)) :
    ∃ back, body instructions count frame = ok (.done
      (.Refused ⟨refused.pending, after⟩ (.Analysis frame.instruction refused.error),
        polygon, capture, frame.guards, back)) := by
  have stop : ¬ frame.instruction ≥ count := by scalar_tac
  simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop,
    charged, bind_tc_ok, selected, called, GuardedAnalysisRefusal.into_parts]
  exact ⟨_, rfl⟩

theorem resume_pending (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (after : Fuel) (resumed : PendingGuardedDelay)
    (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
    (next : Std.Usize) (active : frame.instruction.val < count.val)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok .Resume)
    (called : PendingGuardedDelay.resume frame.pending frame.guards =
      ok (.Pending resumed, helperBack, guards))
    (added : frame.instruction + 1#usize = ok next) :
    ∃ back, body instructions count frame = ok (.cont (Frame.encode
      { frame with back, pending := resumed, fuel := after, instruction := next, guards })) := by
  have stop : ¬ frame.instruction ≥ count := by scalar_tac
  simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop,
    charged, bind_tc_ok, selected, called, added]
  exact ⟨_, rfl⟩

theorem resume_ready (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) (after : Fuel) (prepared : PreparedGuardedDelay)
    (helperBack : GuardedDelayProgress → PendingGuardedDelay) (guards : CellGuardBudget)
    (active : frame.instruction.val < count.val)
    (charged : Fuel.charge frame.fuel = ok (true, after))
    (selected : Array.index_usize instructions frame.instruction = ok .Resume)
    (called : PendingGuardedDelay.resume frame.pending frame.guards =
      ok (.Ready prepared, helperBack, guards)) :
    ∃ back, body instructions count frame = ok (.done
      (.Ready prepared after, frame.polygon, frame.capture, guards, back)) := by
  have stop : ¬ frame.instruction ≥ count := by scalar_tac
  simp only [body, GuardedRun.run_admitted_loop.body, if_neg stop,
    charged, bind_tc_ok, selected, called]
  exact ⟨_, rfl⟩

end Navier.Verification.GuardedRunExecution
