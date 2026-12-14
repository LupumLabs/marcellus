import Navier.ReleaseSource.Funs

/-! Commit preserves the complete prepared return. Preparation and native deposit arithmetic are separate. -/

namespace Navier.ReleaseProofs

open Aeneas Aeneas.Std Result WP
open NavierReleaseSource.hybrid
open minerva.metis.petri.execution

/-- The backward owner after installation, including the retired marking scratch. -/
def installedOwner (prepared : PreparedRelease) (remaining : U64) : PreparedRelease :=
  { prepared with
    state := prepared.candidate
    firing := { prepared.firing with
      state := { prepared.firing.state with
        marking := prepared.firing.state.candidate
        candidate := prepared.firing.state.marking
        «local» := ()
        remaining := remaining } } }

theorem commit_installs_candidate (prepared : PreparedRelease)
    (available : 0 < prepared.firing.state.remaining.val) :
    ∃ remaining, remaining.val + 1 = prepared.firing.state.remaining.val ∧
      PreparedRelease.commit prepared =
        ok ((prepared.state, prepared.acceptance), installedOwner prepared remaining) := by
  obtain ⟨remaining, hremaining, hvalue, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := prepared.firing.state.remaining) (y := 1#u64) (by scalar_tac))
  exact ⟨remaining, by scalar_tac, by
    simp [PreparedRelease.commit, PetriFiring.apply, ExecutionState.commit_firing,
      PreparedRelease.commit.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64SharedTupleUsizeResultTupleInfallible.call_once,
      core.mem.replace, core.mem.swap, hremaining, installedOwner]⟩

theorem caller_installs_candidate (prepared : PreparedRelease)
    (available : 0 < prepared.firing.state.remaining.val) :
    ∃ remaining, remaining.val + 1 = prepared.firing.state.remaining.val ∧
      commit_release_extraction_root prepared =
        ok ((prepared.state, prepared.acceptance), installedOwner prepared remaining) := by
  obtain ⟨remaining, count, installed⟩ := commit_installs_candidate prepared available
  exact ⟨remaining, count, by
    simp [commit_release_extraction_root, installed, installedOwner]⟩

/-- Evidence on the candidate transfers to the actual installed state and returned receipt. -/
theorem caller_retains_evidence (prepared : PreparedRelease)
    (available : 0 < prepared.firing.state.remaining.val)
    (P : NavierSource.hybrid.State → NavierSource.hybrid.Acceptance → Prop)
    (candidate : P prepared.candidate prepared.acceptance) :
    ∃ remaining, remaining.val + 1 = prepared.firing.state.remaining.val ∧
      commit_release_extraction_root prepared =
        ok ((prepared.state, prepared.acceptance), installedOwner prepared remaining) ∧
      P (installedOwner prepared remaining).state prepared.acceptance := by
  obtain ⟨remaining, count, installed⟩ := caller_installs_candidate prepared available
  exact ⟨remaining, count, installed, candidate⟩

end Navier.ReleaseProofs

/-- info: 'Navier.ReleaseProofs.installedOwner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.installedOwner
/-- info: 'Navier.ReleaseProofs.commit_installs_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.commit_installs_candidate
/-- info: 'Navier.ReleaseProofs.caller_installs_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.caller_installs_candidate
/-- info: 'Navier.ReleaseProofs.caller_retains_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseProofs.caller_retains_evidence
