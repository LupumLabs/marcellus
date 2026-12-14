import Navier.ReleaseCommit

/-! Actual Minerva preparation returns justify release commitment and gate restoration. -/

namespace Navier.ReleasePreparation

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open execution
open NavierReleaseSource.hybrid
open Navier.ReleaseProofs

abbrev Gate := PetriExecution Unit
abbrev Firing := PetriFiring Unit
abbrev Selection := core.result.Result Firing PetriSelectionError
abbrev Restore := Selection → Gate

/-- Preparation preserves committed state and allowance; scratch may change. -/
structure Ready (source : Gate) (action : Usize) (firing : Firing) (restore : Restore) : Prop where
  preserved : firing =
    { state := { source.state with candidate := firing.state.candidate }, action }
  allowance : 0 < firing.state.remaining.val
  restore_ok : ∀ next, restore (.Ok next) = { source with state := next.state }
  restore_error : ∀ error, restore (.Err error) =
    { source with state := { source.state with candidate := firing.state.candidate } }

/-- Refusal may retain partial scratch writes, independent of the backward argument. -/
def Refused (source : Gate) (restore : Restore) : Prop :=
  ∃ scratch, ∀ next, restore next =
    { source with state := { source.state with candidate := scratch } }

def Returned (source : Gate) (action : Usize) (result : Selection) (restore : Restore) : Prop :=
  match result with
  | .Ok firing => Ready source action firing restore
  | .Err _ => Refused source restore

private theorem deref_mut_eq (values : alloc.vec.Vec U64) :
    alloc.vec.Vec.deref_mut values =
      (alloc.vec.Vec.deref values,
        fun next : Slice U64 => (⟨next.val, next.property⟩ : alloc.vec.Vec U64)) := rfl

private theorem firing_positive (marking pre post scratch next : Slice U64) (remaining : U64)
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), next)) :
    0 < remaining.val := by
  by_contra h
  have empty : remaining = 0#u64 := by scalar_tac
  unfold firing.prepare at returned
  cases enabled : firing.enabled marking pre <;> simp only [enabled] at returned
  case ok value => cases value <;> simp [empty] at returned
  case fail => simp at returned
  case div => simp at returned

theorem returned_frame (source : Gate) (action : Usize) (result : Selection) (restore : Restore)
    (returned : PetriExecution.prepare source action = ok (result, restore)) :
    Returned source action result restore := by
  unfold PetriExecution.prepare at returned
  cases lookup : PetriNet.transition source.net action <;> simp only [lookup] at returned
  case fail => simp at returned
  case div => simp at returned
  case ok transition =>
    cases transition with
    | Err error =>
      simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at returned
      rcases returned with ⟨rfl, rfl⟩
      exact ⟨source.state.candidate, fun _ => by cases source; rfl⟩
    | Ok transition =>
      simp only [bind_tc_ok, deref_mut_eq, lift] at returned
      simp only [uncurry] at returned
      cases prepared : firing.prepare (alloc.vec.Vec.deref source.state.marking)
          transition.pre transition.post source.state.remaining
          (alloc.vec.Vec.deref source.state.candidate) <;> simp only [prepared] at returned
      case fail => simp at returned
      case div => simp at returned
      case ok value =>
        obtain ⟨outcome, scratch⟩ := value
        cases outcome with
        | Err error =>
          simp only [bind_tc_ok] at returned
          rcases returned with ⟨rfl, rfl⟩
          exact ⟨_, fun _ => rfl⟩
        | Ok value =>
          cases value
          have positive := firing_positive _ _ _ _ _ _ prepared
          simp only [bind_tc_ok] at returned
          rcases returned with ⟨rfl, rfl⟩
          exact ⟨rfl, positive, fun _ => rfl, fun _ => rfl⟩

theorem refusal_restores_committed_state (source : Gate) (action : Usize)
    (error : PetriSelectionError) (restore : Restore)
    (returned : PetriExecution.prepare source action = ok (.Err error, restore)) :
    Refused source restore :=
  returned_frame source action (.Err error) restore returned

/-- The generated controller preparation return discharges commit's allowance premise. -/
theorem prepared_commit (source : Gate) (prepared : PreparedRelease) (restore : Restore)
    (returned : PetriExecution.prepare source 0#usize = ok (.Ok prepared.firing, restore)) :
    ∃ remaining, remaining.val + 1 = source.state.remaining.val ∧
      commit_release_extraction_root prepared =
        ok ((prepared.state, prepared.acceptance), installedOwner prepared remaining) ∧
      restore (.Ok (installedOwner prepared remaining).firing) =
        { source with state :=
          { marking := prepared.firing.state.candidate, candidate := source.state.marking,
            «local» := (), remaining } } := by
  have ready : Ready source 0#usize prepared.firing restore :=
    returned_frame source 0#usize (.Ok prepared.firing) restore returned
  have marking := congrArg (fun firing : Firing => firing.state.marking) ready.preserved
  have allowance := congrArg (fun firing : Firing => firing.state.remaining) ready.preserved
  obtain ⟨remaining, count, committed⟩ := caller_installs_candidate prepared ready.allowance
  refine ⟨remaining, ?_, committed, ?_⟩
  · simpa only [allowance] using count
  · rw [ready.restore_ok]
    simp only [installedOwner, marking]

theorem exhausted_cannot_prepare (source : Gate) (action : Usize) (firing : Firing)
    (restore : Restore) (empty : source.state.remaining = 0#u64) :
    PetriExecution.prepare source action ≠ ok (.Ok firing, restore) := by
  intro returned
  have ready : Ready source action firing restore :=
    returned_frame source action (.Ok firing) restore returned
  have allowance := congrArg (fun firing : Firing => firing.state.remaining) ready.preserved
  have positive := ready.allowance
  simp only [allowance, empty] at positive
  scalar_tac

end Navier.ReleasePreparation

/-- info: 'Navier.ReleasePreparation.Gate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.Gate
/-- info: 'Navier.ReleasePreparation.Firing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.Firing
/-- info: 'Navier.ReleasePreparation.Selection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.Selection
/-- info: 'Navier.ReleasePreparation.Restore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.Restore
/-- info: 'Navier.ReleasePreparation.Ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.Ready
/-- info: 'Navier.ReleasePreparation.Refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.Refused
/-- info: 'Navier.ReleasePreparation.Returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.Returned
/-- info: 'Navier.ReleasePreparation.returned_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.returned_frame
/-- info: 'Navier.ReleasePreparation.refusal_restores_committed_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.refusal_restores_committed_state
/-- info: 'Navier.ReleasePreparation.prepared_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.prepared_commit
/-- info: 'Navier.ReleasePreparation.exhausted_cannot_prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleasePreparation.exhausted_cannot_prepare
