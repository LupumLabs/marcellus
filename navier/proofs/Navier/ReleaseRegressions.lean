import Navier.ReleasePreparation

namespace Navier.ReleaseProofs.Regressions

open Aeneas Aeneas.Std Result
open NavierReleaseSource.hybrid
open minerva.metis.petri.execution

theorem prepared_last_allowance (source : ReleasePreparation.Gate)
    (prepared : PreparedRelease) (restore : ReleasePreparation.Restore)
    (returned : PetriExecution.prepare source 0#usize = ok (.Ok prepared.firing, restore))
    (last : source.state.remaining = 1#u64) :
    commit_release_extraction_root prepared =
      ok ((prepared.state, prepared.acceptance), installedOwner prepared 0#u64) ∧
    restore (.Ok (installedOwner prepared 0#u64).firing) =
      { source with state :=
        { marking := prepared.firing.state.candidate, candidate := source.state.marking,
          «local» := (), remaining := 0#u64 } } := by
  obtain ⟨remaining, count, committed, restored⟩ :=
    ReleasePreparation.prepared_commit source prepared restore returned
  have zero : remaining = 0#u64 := by scalar_tac
  simpa only [zero] using And.intro committed restored

theorem refusal_ignores_backward_argument (source : ReleasePreparation.Gate) (action : Usize)
    (error : PetriSelectionError) (restore : ReleasePreparation.Restore)
    (returned : PetriExecution.prepare source action = ok (.Err error, restore))
    (first second : ReleasePreparation.Selection) :
    restore first = restore second := by
  obtain ⟨scratch, restored⟩ :=
    ReleasePreparation.refusal_restores_committed_state source action error restore returned
  rw [restored first, restored second]

theorem last_allowance (prepared : PreparedRelease)
    (last : prepared.firing.state.remaining = 1#u64) :
    commit_release_extraction_root prepared =
      ok ((prepared.state, prepared.acceptance), installedOwner prepared 0#u64) := by
  obtain ⟨remaining, count, installed⟩ := caller_installs_candidate prepared (by simp [last])
  have zero : remaining = 0#u64 := by scalar_tac
  simpa [zero] using installed

/-- An invalid exhausted prepared value has no successful lowered return. -/
theorem exhausted_allowance (prepared : PreparedRelease)
    (empty : prepared.firing.state.remaining = 0#u64) :
    commit_release_extraction_root prepared = fail .integerOverflow := by
  have underflow : (0#u64 - 1#u64) = fail .integerOverflow := rfl
  simp [commit_release_extraction_root, PreparedRelease.commit, PetriFiring.apply,
    ExecutionState.commit_firing,
    PreparedRelease.commit.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64SharedTupleUsizeResultTupleInfallible.call_once,
    core.mem.replace, core.mem.swap, empty, underflow]

theorem installed_particle_absent (prepared : PreparedRelease)
    (available : 0 < prepared.firing.state.remaining.val)
    (removed : prepared.candidate.particle = none) :
    ∃ remaining, remaining.val + 1 = prepared.firing.state.remaining.val ∧
      commit_release_extraction_root prepared =
        ok ((prepared.state, prepared.acceptance), installedOwner prepared remaining) ∧
      (installedOwner prepared remaining).state.particle = none :=
  caller_retains_evidence prepared available (fun state _ => state.particle = none) removed

theorem firing_frame (prepared : PreparedRelease)
    (available : 0 < prepared.firing.state.remaining.val) :
    ∃ remaining, remaining.val + 1 = prepared.firing.state.remaining.val ∧
      commit_release_extraction_root prepared =
        ok ((prepared.state, prepared.acceptance), installedOwner prepared remaining) ∧
      (installedOwner prepared remaining).firing.action = prepared.firing.action ∧
      (installedOwner prepared remaining).firing.state.marking = prepared.firing.state.candidate ∧
      (installedOwner prepared remaining).firing.state.candidate = prepared.firing.state.marking := by
  obtain ⟨remaining, count, installed⟩ := caller_installs_candidate prepared available
  exact ⟨remaining, count, installed, rfl, rfl, rfl⟩

end Navier.ReleaseProofs.Regressions

/-- info: 'Navier.ReleaseProofs.Regressions.last_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.Regressions.last_allowance
/-- info: 'Navier.ReleaseProofs.Regressions.exhausted_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.Regressions.exhausted_allowance
/-- info: 'Navier.ReleaseProofs.Regressions.installed_particle_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.Regressions.installed_particle_absent
/-- info: 'Navier.ReleaseProofs.Regressions.firing_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.Regressions.firing_frame

/-- info: 'Navier.ReleaseProofs.Regressions.prepared_last_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.Regressions.prepared_last_allowance
/--
info: 'Navier.ReleaseProofs.Regressions.refusal_ignores_backward_argument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.ReleaseProofs.Regressions.refusal_ignores_backward_argument
