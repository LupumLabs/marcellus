import Navier.ReleasePreparation

/-! Physical preparation preserves the actual deposited words, checker return and both owners. -/

namespace Navier.ReleaseConstruction

open Aeneas Aeneas.Std Result
open NavierReleaseSource NavierReleaseSource.hybrid
open Navier.ReleasePreparation (Gate Firing)
open Navier.ReleaseProofs

abbrev Selection (E : Type) := core.result.Result PreparedRelease (release.PreparationError E)

def candidate (source : State) (dissolved : alloc.vec.Vec F64) : State :=
  { source with dissolved, particle := none }

def owner (firing : Firing) (source : State) (dissolved : alloc.vec.Vec F64)
    (acceptance : Acceptance) : PreparedRelease :=
  { firing, state := source, candidate := candidate source dissolved, acceptance }

def restore {E : Type} (firing : Firing) (source : State) (result : Selection E) : Firing × State :=
  match result with
  | .Ok prepared => (prepared.firing, prepared.state)
  | .Err _ => (firing, source)

variable {E Deposit Check : Type}
variable (depositCall : core.ops.function.FnOnce Deposit (Slice F64 × Particle) (alloc.vec.Vec F64))
  (checkCall : core.ops.function.FnOnce Check (State × Occurrence) (core.result.Result Acceptance E))
  (firing : Firing) (source : State) (deposit : Deposit) (check : Check)

theorem no_particle (absent : source.particle = none) :
    release.prepare depositCall checkCall firing source deposit check =
      ok (.Err .NoParticle, fun _ => (firing, source)) := by
  simp [release.prepare, absent]

variable (particle : Particle) (present : source.particle = some particle)

include present

theorem deposit_failure (error : Aeneas.Std.Error)
    (failed : depositCall.call_once deposit (alloc.vec.Vec.deref source.dissolved, particle) = fail error) :
    release.prepare depositCall checkCall firing source deposit check = fail error := by
  simp [release.prepare, present, failed]

theorem deposit_divergence
    (diverged : depositCall.call_once deposit (alloc.vec.Vec.deref source.dissolved, particle) = div) :
    release.prepare depositCall checkCall firing source deposit check = div := by
  simp [release.prepare, present, diverged]

variable (dissolved : alloc.vec.Vec F64)
  (deposited : depositCall.call_once deposit (alloc.vec.Vec.deref source.dissolved, particle) = ok dissolved)

include deposited

theorem check_refusal (error : E)
    (refused : checkCall.call_once check (candidate source dissolved, .Release source.time) = ok (.Err error)) :
    release.prepare depositCall checkCall firing source deposit check =
      ok (.Err (.Check error), fun _ => (firing, source)) := by
  simp only [candidate] at refused
  simp [release.prepare, present, deposited, refused]

theorem check_failure (error : Aeneas.Std.Error)
    (failed : checkCall.call_once check (candidate source dissolved, .Release source.time) = fail error) :
    release.prepare depositCall checkCall firing source deposit check = fail error := by
  simp only [candidate] at failed
  simp [release.prepare, present, deposited, failed]

theorem check_divergence
    (diverged : checkCall.call_once check (candidate source dissolved, .Release source.time) = div) :
    release.prepare depositCall checkCall firing source deposit check = div := by
  simp only [candidate] at diverged
  simp [release.prepare, present, deposited, diverged]

theorem check_success (acceptance : Acceptance)
    (checked : checkCall.call_once check (candidate source dissolved, .Release source.time) = ok (.Ok acceptance)) :
    release.prepare depositCall checkCall firing source deposit check =
      ok (.Ok (owner firing source dissolved acceptance), restore firing source) := by
  simp only [candidate] at checked
  simp [release.prepare, present, deposited, checked, owner, candidate]
  funext result
  cases result <;> rfl

omit present deposited

theorem successful_return (prepared : PreparedRelease) (back : Selection E → Firing × State)
    (actual : release.prepare depositCall checkCall firing source deposit check = ok (.Ok prepared, back)) :
    ∃ particle dissolved,
      source.particle = some particle ∧
      depositCall.call_once deposit (alloc.vec.Vec.deref source.dissolved, particle) = ok dissolved ∧
      checkCall.call_once check (candidate source dissolved, .Release source.time) = ok (.Ok prepared.acceptance) ∧
      prepared = owner firing source dissolved prepared.acceptance ∧
      back = restore firing source := by
  unfold release.prepare at actual
  cases found : source.particle with
  | none => simp [found] at actual
  | some particle =>
    simp only [found] at actual
    cases deposited : depositCall.call_once deposit (alloc.vec.Vec.deref source.dissolved, particle) with
    | fail error => simp [deposited] at actual
    | div => simp [deposited] at actual
    | ok dissolved =>
      simp only [deposited, bind_tc_ok] at actual
      cases checked : checkCall.call_once check (candidate source dissolved, .Release source.time) with
      | fail error => simp [candidate] at checked; simp [checked] at actual
      | div => simp [candidate] at checked; simp [checked] at actual
      | ok result =>
        have checked' := checked
        simp only [candidate] at checked'
        cases result with
        | Err error => simp [checked'] at actual
        | Ok acceptance =>
          simp only [checked', bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
            core.result.Result.Ok.injEq] at actual
          rcases actual with ⟨rfl, rfl⟩
          refine ⟨particle, dissolved, rfl, deposited, checked, rfl, ?_⟩
          funext result
          cases result <;> rfl

theorem refusal_restores (error : release.PreparationError E) (back : Selection E → Firing × State)
    (actual : release.prepare depositCall checkCall firing source deposit check = ok (.Err error, back)) :
    ∀ result, back result = (firing, source) := by
  unfold release.prepare at actual
  cases found : source.particle with
  | none =>
    simp only [found, Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨_, rfl⟩
    exact fun _ => rfl
  | some particle =>
    simp only [found] at actual
    cases deposited : depositCall.call_once deposit (alloc.vec.Vec.deref source.dissolved, particle) with
    | fail error => simp [deposited] at actual
    | div => simp [deposited] at actual
    | ok dissolved =>
      simp only [deposited, bind_tc_ok] at actual
      cases checked : checkCall.call_once check (candidate source dissolved, .Release source.time) with
      | fail error => simp [candidate] at checked; simp [checked] at actual
      | div => simp [candidate] at checked; simp [checked] at actual
      | ok result =>
        simp only [candidate] at checked
        cases result with
        | Ok acceptance => simp [checked] at actual
        | Err error =>
          simp only [checked, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
          rcases actual with ⟨_, rfl⟩
          exact fun _ => rfl

/-- Both generated backward returns consume the same committed firing. -/
theorem commit_restores_owners (gate : Gate) (gateBack : ReleasePreparation.Restore)
    (admitted : minerva.metis.petri.execution.PetriExecution.prepare gate 0#usize = ok (.Ok firing, gateBack))
    (prepared : PreparedRelease) (back : Selection E → Firing × State)
    (actual : release.prepare depositCall checkCall firing source deposit check = ok (.Ok prepared, back)) :
    ∃ remaining, remaining.val + 1 = gate.state.remaining.val ∧
      commit_release_extraction_root prepared =
        ok ((source, prepared.acceptance), installedOwner prepared remaining) ∧
      back (.Ok (installedOwner prepared remaining)) =
        ((installedOwner prepared remaining).firing, prepared.candidate) ∧
      gateBack (.Ok (installedOwner prepared remaining).firing) =
        { gate with state :=
          { marking := firing.state.candidate, candidate := gate.state.marking,
            «local» := (), remaining } } ∧
      prepared.candidate.time = source.time ∧ prepared.candidate.particle = none := by
  obtain ⟨particle, dissolved, _, _, _, same, returned⟩ :=
    successful_return depositCall checkCall firing source deposit check prepared back actual
  have firing_eq : prepared.firing = firing := congrArg PreparedRelease.firing same
  have source_eq : prepared.state = source := congrArg PreparedRelease.state same
  obtain ⟨remaining, count, committed, restored⟩ :=
    ReleasePreparation.prepared_commit gate prepared gateBack (by simpa only [firing_eq] using admitted)
  refine ⟨remaining, count, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [source_eq] using committed
  · rw [returned]
    rfl
  · simpa only [firing_eq] using restored
  · exact congrArg (fun prepared : PreparedRelease => prepared.candidate.time) same
  · exact congrArg (fun prepared : PreparedRelease => prepared.candidate.particle) same

end Navier.ReleaseConstruction

/--
info: 'Navier.ReleaseConstruction.Selection' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.Selection
/--
info: 'Navier.ReleaseConstruction.candidate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.candidate
/--
info: 'Navier.ReleaseConstruction.owner' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.owner
/--
info: 'Navier.ReleaseConstruction.restore' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.restore
/--
info: 'Navier.ReleaseConstruction.no_particle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.no_particle
/--
info: 'Navier.ReleaseConstruction.deposit_failure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.deposit_failure
/--
info: 'Navier.ReleaseConstruction.deposit_divergence' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.deposit_divergence
/--
info: 'Navier.ReleaseConstruction.check_refusal' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.check_refusal
/--
info: 'Navier.ReleaseConstruction.check_failure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.check_failure
/--
info: 'Navier.ReleaseConstruction.check_divergence' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.check_divergence
/--
info: 'Navier.ReleaseConstruction.check_success' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.check_success
/--
info: 'Navier.ReleaseConstruction.successful_return' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.successful_return
/--
info: 'Navier.ReleaseConstruction.refusal_restores' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.refusal_restores
/--
info: 'Navier.ReleaseConstruction.commit_restores_owners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.ReleaseConstruction.commit_restores_owners
