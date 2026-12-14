import Navier.ReleaseCallerSource.Funs
import Navier.ReleaseConstruction
import Navier.Release.AuditedFaces

/-! Actual public calls retain their native effects, geometry and returned owners. -/

open Aeneas Aeneas.Std Result
open NavierReleaseCallerSource NavierReleaseCallerSource.hybrid
open Navier.ReleasePreparation (Firing)

namespace Navier.SourceProofs.PublicRelease

variable [NavierSource.PublicTypes] [Operations]

abbrev Restore := core.result.Result Firing NavierReleaseCallerSource.minerva.metis.petri.execution.PetriSelectionError →
  _root_.minerva.metis.petri.execution.PetriExecution Unit

abbrev Preparation := core.result.Result PreparedRelease HybridError
abbrev Audited := core.result.Result audit.PreparedAuditedRelease audit.AuditedReleaseError
abbrev Budget := reference.release.audit.AuditBudget

abbrev depositCall :=
  Simulation.prepare_release.closure.Insts.CoreOpsFunctionFnOncePairSharedSliceF64ParticleVecF64
abbrev checkCall :=
  Simulation.prepare_release.closure_1.Insts.CoreOpsFunctionFnOncePairSharedStateOccurrenceResultAcceptanceHybridError

omit [NavierSource.PublicTypes] [Operations] in
theorem preparation_shared {E Deposit Check : Type}
    (deposit : core.ops.function.FnOnce Deposit (Slice F64 × Particle) (alloc.vec.Vec F64))
    (check : core.ops.function.FnOnce Check (State × Occurrence) (core.result.Result Acceptance E)) :
    release.prepare deposit check = NavierReleaseSource.hybrid.release.prepare deposit check := rfl

omit [NavierSource.PublicTypes] [Operations] in
theorem audit_shared : audit.audit_prepared = NavierAuditedSource.hybrid.audit.audit_prepared := rfl

def resume (source : Simulation) (prepared : PreparedRelease) (gateBack : Restore)
    (returned : Preparation) : Simulation :=
  let owner := match returned with
    | .Ok next => next
    | .Err _ => prepared
  { source with gate := gateBack (.Ok owner.firing), state := owner.state }

theorem prepare_success (source : Simulation) (firing : Firing) (gateBack : Restore)
    (particle : Particle) (dissolved : alloc.vec.Vec F64) (acceptance : Acceptance)
    (selected : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize = ok (.Ok firing, gateBack))
    (present : source.state.particle = some particle)
    (deposited : release.deposit source.model (alloc.vec.Vec.deref source.state.dissolved) particle = ok dissolved)
    (checked : Simulation.check_state source.model source.initial_inventory source.tolerance
      (Navier.ReleaseConstruction.candidate source.state dissolved) (.Release source.state.time) = ok (.Ok acceptance)) :
    let prepared := Navier.ReleaseConstruction.owner firing source.state dissolved acceptance
    Simulation.prepare_release source = ok (.Ok prepared, resume source prepared gateBack) := by
  dsimp only [Navier.ReleaseConstruction.candidate] at checked
  simp! only [Simulation.prepare_release, selected, bind_tc_ok, release.prepare, present,
    Simulation.prepare_release.closure.Insts.CoreOpsFunctionFnOncePairSharedSliceF64ParticleVecF64,
    Simulation.prepare_release.closure.Insts.CoreOpsFunctionFnOncePairSharedSliceF64ParticleVecF64.call_once,
    Simulation.prepare_release.closure_1.Insts.CoreOpsFunctionFnOncePairSharedStateOccurrenceResultAcceptanceHybridError,
    Simulation.prepare_release.closure_1.Insts.CoreOpsFunctionFnOncePairSharedStateOccurrenceResultAcceptanceHybridError.call_once,
    deposited, checked]
  apply congrArg Result.ok
  apply Prod.ext
  · rfl
  · funext returned
    cases returned with
    | Err error => rfl
    | Ok next => cases next; rfl

structure PreparationExecution (source : Simulation) (prepared : PreparedRelease)
    (back : Preparation → Simulation) where
  firing : Firing
  gateBack : Restore
  particle : Particle
  dissolved : alloc.vec.Vec F64
  selected : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize = ok (.Ok firing, gateBack)
  present : source.state.particle = some particle
  deposited : release.deposit source.model (alloc.vec.Vec.deref source.state.dissolved) particle = ok dissolved
  checked : Simulation.check_state source.model source.initial_inventory source.tolerance
    (Navier.ReleaseConstruction.candidate source.state dissolved) (.Release source.state.time) = ok (.Ok prepared.acceptance)
  owner : prepared = Navier.ReleaseConstruction.owner firing source.state dissolved prepared.acceptance
  backward : back = resume source prepared gateBack

theorem prepare_returned (source : Simulation) (prepared : PreparedRelease)
    (back : Preparation → Simulation)
    (actual : Simulation.prepare_release source = ok (.Ok prepared, back)) :
    Nonempty (PreparationExecution source prepared back) := by
  cases selected : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize with
  | fail error => simp only [Simulation.prepare_release, selected, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [Simulation.prepare_release, selected, bind_tc_div, reduceCtorEq] at actual
  | ok value =>
    obtain ⟨result, gateBack⟩ := value
    cases result with
    | Err error => simp! only [Simulation.prepare_release, selected, bind_tc_ok, Result.ok.injEq,
        Prod.mk.injEq, reduceCtorEq, false_and] at actual
    | Ok firing =>
      cases built : release.prepare depositCall checkCall firing source.state source.model
          (source.model, source.initial_inventory, source.tolerance) with
      | fail error => simp! only [Simulation.prepare_release, selected, built, bind_tc_ok, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [Simulation.prepare_release, selected, built, bind_tc_ok, bind_tc_div, reduceCtorEq] at actual
      | ok pair =>
        obtain ⟨result, bodyBack⟩ := pair
        cases result with
        | Err error => cases error <;> simp! only [Simulation.prepare_release, selected, built,
            HybridError.from_release, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at actual
        | Ok pending =>
          obtain ⟨particle, dissolved, present, deposited, checked, owner, _⟩ :=
            Navier.ReleaseConstruction.successful_return depositCall checkCall firing source.state source.model
              (source.model, source.initial_inventory, source.tolerance) pending bodyBack
              (by simpa only [preparation_shared] using built)
          have nativeDeposit : release.deposit source.model (alloc.vec.Vec.deref source.state.dissolved) particle = ok dissolved := deposited
          have nativeCheck : Simulation.check_state source.model source.initial_inventory source.tolerance
              (Navier.ReleaseConstruction.candidate source.state dissolved) (.Release source.state.time) = ok (.Ok pending.acceptance) := checked
          have success := prepare_success source firing gateBack particle dissolved pending.acceptance selected present nativeDeposit nativeCheck
          rw [← owner] at success
          have same := Result.ok.inj (success.symm.trans actual)
          obtain ⟨same, backward⟩ := Prod.mk.inj same
          have same := core.result.Result.Ok.inj same
          subst prepared
          exact ⟨⟨firing, gateBack, particle, dissolved, selected, present, nativeDeposit, nativeCheck, owner, backward.symm⟩⟩

def resumeAudit (prepared : PreparedRelease) (back : Preparation → Simulation)
    (auditBack : Audited → PreparedRelease) (returned : Audited) : Simulation :=
  back (.Ok { prepared with firing := (auditBack returned).firing, state := (auditBack returned).state })

theorem preparation_refused (source : Simulation) (budget : Budget)
    (error : HybridError) (back : Preparation → Simulation)
    (actual : Simulation.prepare_release source = ok (.Err error, back)) :
    audit.Simulation.prepare_release_audited source budget =
      ok (.Err (.Preparation error), fun _ => back (.Err error), budget) := by
  simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length, actual, bind_tc_ok]

theorem audit_called (source : Simulation) (budget next : Budget)
    (prepared : PreparedRelease) (back : Preparation → Simulation)
    (result : Audited) (auditBack : Audited → PreparedRelease)
    (prepared_call : Simulation.prepare_release source = ok (.Ok prepared, back))
    (audit_call : audit.audit_prepared prepared source.model.length budget = ok (result, auditBack, next)) :
    audit.Simulation.prepare_release_audited source budget =
      ok (result, resumeAudit prepared back auditBack, next) := by
  simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
    prepared_call, audit_call, bind_tc_ok]
  rfl

structure Execution (source : Simulation) (budget : Budget) (pending : audit.PreparedAuditedRelease)
    (back : Audited → Simulation) (next : Budget) where
  prepared : PreparedRelease
  prepareBack : Preparation → Simulation
  auditBack : Audited → PreparedRelease
  prepared_call : Simulation.prepare_release source = ok (.Ok prepared, prepareBack)
  audit_call : audit.audit_prepared prepared source.model.length budget = ok (.Ok pending, auditBack, next)
  backward : back = resumeAudit prepared prepareBack auditBack

theorem returned (source : Simulation) (budget : Budget) (pending : audit.PreparedAuditedRelease)
    (back : Audited → Simulation) (next : Budget)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next)) :
    Nonempty (Execution source budget pending back next) := by
  cases prepared_call : Simulation.prepare_release source with
  | fail error => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
      prepared_call, bind_tc_ok, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
      prepared_call, bind_tc_ok, bind_tc_div, reduceCtorEq] at actual
  | ok pair =>
    obtain ⟨result, prepareBack⟩ := pair
    cases result with
    | Err error => rw [preparation_refused source budget error prepareBack prepared_call] at actual; cases actual
    | Ok prepared =>
      cases audit_call : audit.audit_prepared prepared source.model.length budget with
      | fail error => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
          prepared_call, audit_call, bind_tc_ok, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
          prepared_call, audit_call, bind_tc_ok, bind_tc_div, reduceCtorEq] at actual
      | ok triple =>
        obtain ⟨result, auditBack, remaining⟩ := triple
        rw [audit_called source budget remaining prepared prepareBack result auditBack prepared_call audit_call] at actual
        have ⟨result_eq, rest⟩ := Prod.mk.inj (Result.ok.inj actual)
        have ⟨back_eq, next_eq⟩ := Prod.mk.inj rest
        subst result
        subst remaining
        exact ⟨⟨prepared, prepareBack, auditBack, prepared_call, audit_call, back_eq.symm⟩⟩

/-- Preparation refusal and a refused audit retain different call and budget evidence. -/
inductive RefusalExecution (source : Simulation) (budget : Budget) :
    audit.AuditedReleaseError → (Audited → Simulation) → Budget → Type where
  | preparation (error : HybridError) (back : Preparation → Simulation)
      (actual : Simulation.prepare_release source = ok (.Err error, back)) :
      RefusalExecution source budget (.Preparation error) (fun _ => back (.Err error)) budget
  | audited (prepared : PreparedRelease) (prepareBack : Preparation → Simulation)
      (error : audit.AuditedReleaseError) (auditBack : Audited → PreparedRelease) (next : Budget)
      (prepared_call : Simulation.prepare_release source = ok (.Ok prepared, prepareBack))
      (audit_call : audit.audit_prepared prepared source.model.length budget = ok (.Err error, auditBack, next)) :
      RefusalExecution source budget error (resumeAudit prepared prepareBack auditBack) next

theorem refusal_returned (source : Simulation) (budget : Budget) (error : audit.AuditedReleaseError)
    (back : Audited → Simulation) (next : Budget)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Err error, back, next)) :
    Nonempty (RefusalExecution source budget error back next) := by
  cases prepared_call : Simulation.prepare_release source with
  | fail error => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
      prepared_call, bind_tc_ok, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
      prepared_call, bind_tc_ok, bind_tc_div, reduceCtorEq] at actual
  | ok pair =>
    obtain ⟨result, prepareBack⟩ := pair
    cases result with
    | Err cause =>
      rw [preparation_refused source budget cause prepareBack prepared_call] at actual
      have ⟨same, rest⟩ := Prod.mk.inj (Result.ok.inj actual)
      have ⟨backward, remaining⟩ := Prod.mk.inj rest
      have same := core.result.Result.Err.inj same
      subst error
      subst back
      subst next
      exact ⟨.preparation cause prepareBack prepared_call⟩
    | Ok prepared =>
      cases audit_call : audit.audit_prepared prepared source.model.length budget with
      | fail error => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
          prepared_call, audit_call, bind_tc_ok, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [audit.Simulation.prepare_release_audited, periodic.PeriodicTransport.impl.length,
          prepared_call, audit_call, bind_tc_ok, bind_tc_div, reduceCtorEq] at actual
      | ok triple =>
        obtain ⟨result, auditBack, remaining⟩ := triple
        rw [audit_called source budget remaining prepared prepareBack result auditBack prepared_call audit_call] at actual
        have ⟨same, rest⟩ := Prod.mk.inj (Result.ok.inj actual)
        have ⟨backward, credit⟩ := Prod.mk.inj rest
        subst result
        subst back
        subst remaining
        exact ⟨.audited prepared prepareBack error auditBack next prepared_call audit_call⟩

omit [NavierSource.PublicTypes] [Operations] in
theorem selection_errors_roundtrip
    (native : _root_.minerva.metis.petri.execution.PetriSelectionError)
    (localError : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriSelectionError) :
    nativeSelectionError (selectionError native) = native ∧
      selectionError (nativeSelectionError localError) = localError := by
  constructor <;> cases native <;> cases localError <;> rfl

omit [NavierSource.PublicTypes] [Operations] in
theorem selection_ready (source : Navier.ReleasePreparation.Gate) (firing : Firing) (back : Restore)
    (actual : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source 0#usize =
      ok (.Ok firing, back)) :
    firing.state = { source.state with candidate := firing.state.candidate } ∧
      firing.state.remaining = source.state.remaining ∧ 0 < firing.state.remaining.val ∧
      ∀ next, back (.Ok next) = { source with state := next.state } := by
  unfold NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare at actual
  cases called : _root_.minerva.metis.petri.execution.PetriExecution.prepare source 0#usize with
  | fail error => simp only [called, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [called, bind_tc_div, reduceCtorEq] at actual
  | ok pair =>
    obtain ⟨result, nativeBack⟩ := pair
    cases result with
    | Err error => simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at actual
    | Ok selected =>
      simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
      obtain ⟨rfl, backward⟩ := actual
      have ready := Navier.ReleasePreparation.returned_frame source 0#usize (.Ok selected) nativeBack called
      refine ⟨?_, ?_, ready.allowance, ?_⟩
      · rw [ready.preserved]
      · rw [ready.preserved]
      · intro next
        rw [← backward]
        exact ready.restore_ok next

theorem face_evidence (source : Simulation) (budget : Budget) (pending : audit.PreparedAuditedRelease)
    (back : Audited → Simulation) (next : Budget)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next)) :
    ∃ (particle : Particle) (words : reference.release.audit.Words)
      (valid : ReleaseAudit.InputAdmitted words),
      source.state.particle = some particle ∧
      words = AuditedRelease.inputWords (alloc.vec.Vec.deref source.state.dissolved)
        (alloc.vec.Vec.deref pending.prepared.candidate.dissolved) source.model.length particle ∧
      NavierAuditedSource.hybrid.audit.ReleaseAudit.words pending.audit = ok words ∧
      AuditedRelease.FaceEvidence pending.audit words valid := by
  obtain ⟨execution⟩ := returned source budget pending back next actual
  obtain ⟨preparation⟩ := prepare_returned source execution.prepared execution.prepareBack execution.prepared_call
  have prepared_source : execution.prepared.state = source.state := congrArg (fun value : PreparedRelease => value.state) preparation.owner
  have audited := execution.audit_call
  rw [audit_shared] at audited
  obtain ⟨_, same, _⟩ := AuditedRelease.prepare_evidence _ _ _ _ _ _ audited
  obtain ⟨particle, words, valid, present, bound, read, faces⟩ := AuditedRelease.prepare_faces _ _ _ _ _ _ audited
  exact ⟨particle, words, valid, by simpa only [prepared_source] using present,
    by simpa only [same, prepared_source] using bound, read, faces⟩

theorem commit_returns_owner (source : Simulation) (budget : Budget) (pending : audit.PreparedAuditedRelease)
    (back : Audited → Simulation) (next : Budget)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next)) :
    ∃ remaining, remaining.val + 1 = source.gate.state.remaining.val ∧
      next.remaining.val + 1 = budget.remaining.val ∧
      NavierAuditedSource.hybrid.audit.PreparedAuditedRelease.commit pending = ok
        ((source.state, pending.prepared.acceptance, pending.audit), AuditedRelease.installedAudit pending remaining) ∧
      back (.Ok (AuditedRelease.installedAudit pending remaining)) =
        { source with
          gate := { source.gate with state := (AuditedRelease.installedAudit pending remaining).prepared.firing.state }
          state := pending.prepared.candidate } := by
  obtain ⟨execution⟩ := returned source budget pending back next actual
  obtain ⟨preparation⟩ := prepare_returned source execution.prepared execution.prepareBack execution.prepared_call
  obtain ⟨_, allowance, positive, restored⟩ := selection_ready source.gate preparation.firing preparation.gateBack preparation.selected
  have firing_eq : execution.prepared.firing = preparation.firing := congrArg (fun value : PreparedRelease => value.firing) preparation.owner
  have source_eq : execution.prepared.state = source.state := congrArg (fun value : PreparedRelease => value.state) preparation.owner
  have audited := execution.audit_call
  rw [audit_shared] at audited
  obtain ⟨_, same, _⟩ := AuditedRelease.prepare_evidence _ _ _ _ _ _ audited
  obtain ⟨remaining, debit, committed, resumed, auditDebit⟩ := AuditedRelease.commit_resumes _ _ _ _ _ _ audited
    (by simpa only [firing_eq] using positive)
  refine ⟨remaining, by simpa only [firing_eq, allowance] using debit, auditDebit,
    by simpa only [same, source_eq] using committed, ?_⟩
  simp only [execution.backward, resumeAudit, preparation.backward, resume]
  rw [resumed]
  simp only [AuditedRelease.installedAudit, Navier.ReleaseProofs.installedOwner, restored, same]

theorem cancellation_returns_owner (source : Simulation) (budget : Budget) (pending : audit.PreparedAuditedRelease)
    (back : Audited → Simulation) (next : Budget)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next)) :
    ∃ scratch, back (.Ok pending) =
      { source with gate := { source.gate with state := { source.gate.state with candidate := scratch } } } ∧
      next.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨execution⟩ := returned source budget pending back next actual
  obtain ⟨preparation⟩ := prepare_returned source execution.prepared execution.prepareBack execution.prepared_call
  obtain ⟨frame, _, _, restored⟩ := selection_ready source.gate preparation.firing preparation.gateBack preparation.selected
  have audited := execution.audit_call
  rw [audit_shared] at audited
  obtain ⟨resumed, debit⟩ := AuditedRelease.prepare_cancelled _ _ _ _ _ _ audited
  have firing_eq : execution.prepared.firing = preparation.firing := congrArg (fun value : PreparedRelease => value.firing) preparation.owner
  have source_eq : execution.prepared.state = source.state := congrArg (fun value : PreparedRelease => value.state) preparation.owner
  refine ⟨preparation.firing.state.candidate, ?_, debit⟩
  simp only [execution.backward, resumeAudit, preparation.backward, resume, resumed,
    firing_eq, source_eq, restored]
  exact congrArg (fun state => { source with gate := { source.gate with state } }) frame

theorem audit_refusal_returns_owner (source : Simulation) (budget next : Budget)
    (prepared : PreparedRelease) (prepareBack : Preparation → Simulation)
    (error : audit.AuditedReleaseError) (auditBack : Audited → PreparedRelease)
    (prepared_call : Simulation.prepare_release source = ok (.Ok prepared, prepareBack))
    (audit_call : audit.audit_prepared prepared source.model.length budget = ok (.Err error, auditBack, next)) :
    audit.Simulation.prepare_release_audited source budget =
      ok (.Err error, resumeAudit prepared prepareBack auditBack, next) ∧
    (∃ scratch, ∀ returned, resumeAudit prepared prepareBack auditBack returned =
      { source with gate := { source.gate with state := { source.gate.state with candidate := scratch } } }) ∧
    ((budget.remaining = 0#usize ∧ next = budget ∧ error = .Audit .Exhausted) ∨
      next.remaining.val + 1 = budget.remaining.val) := by
  obtain ⟨preparation⟩ := prepare_returned source prepared prepareBack prepared_call
  obtain ⟨frame, _, _, restored⟩ := selection_ready source.gate preparation.firing preparation.gateBack preparation.selected
  have audited := audit_call
  rw [audit_shared] at audited
  obtain ⟨backward, debit⟩ := AuditedRelease.prepare_refused _ _ _ _ _ _ audited
  refine ⟨audit_called source budget next prepared prepareBack (.Err error) auditBack prepared_call audit_call,
    ⟨preparation.firing.state.candidate, ?_⟩, debit⟩
  have firing_eq : prepared.firing = preparation.firing := congrArg (fun value : PreparedRelease => value.firing) preparation.owner
  have source_eq : prepared.state = source.state := congrArg (fun value : PreparedRelease => value.state) preparation.owner
  intro returned
  simp only [resumeAudit, preparation.backward, resume, backward,
    firing_eq, source_eq, restored]
  exact congrArg (fun state => { source with gate := { source.gate with state } }) frame

end Navier.SourceProofs.PublicRelease

/-- info: 'Navier.SourceProofs.PublicRelease.Restore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.Restore

/-- info: 'Navier.SourceProofs.PublicRelease.Preparation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.Preparation

/-- info: 'Navier.SourceProofs.PublicRelease.Audited' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.Audited

/-- info: 'Navier.SourceProofs.PublicRelease.Budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.Budget

/-- info: 'Navier.SourceProofs.PublicRelease.depositCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.depositCall

/-- info: 'Navier.SourceProofs.PublicRelease.checkCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.checkCall

/-- info: 'Navier.SourceProofs.PublicRelease.preparation_shared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.preparation_shared

/-- info: 'Navier.SourceProofs.PublicRelease.audit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.audit_shared

/-- info: 'Navier.SourceProofs.PublicRelease.resume' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.resume

/-- info: 'Navier.SourceProofs.PublicRelease.prepare_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.prepare_success

/-- info: 'Navier.SourceProofs.PublicRelease.PreparationExecution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.PreparationExecution

/-- info: 'Navier.SourceProofs.PublicRelease.prepare_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.prepare_returned

/-- info: 'Navier.SourceProofs.PublicRelease.resumeAudit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.resumeAudit

/-- info: 'Navier.SourceProofs.PublicRelease.preparation_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.preparation_refused

/-- info: 'Navier.SourceProofs.PublicRelease.audit_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.audit_called

/-- info: 'Navier.SourceProofs.PublicRelease.Execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.Execution

/-- info: 'Navier.SourceProofs.PublicRelease.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.returned

/-- info: 'Navier.SourceProofs.PublicRelease.selection_errors_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.selection_errors_roundtrip

/-- info: 'Navier.SourceProofs.PublicRelease.selection_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.selection_ready

/-- info: 'Navier.SourceProofs.PublicRelease.face_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.face_evidence

/-- info: 'Navier.SourceProofs.PublicRelease.commit_returns_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.commit_returns_owner

/-- info: 'Navier.SourceProofs.PublicRelease.cancellation_returns_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.cancellation_returns_owner

/-- info: 'Navier.SourceProofs.PublicRelease.audit_refusal_returns_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.audit_refusal_returns_owner

/-- info: 'NavierReleaseCallerSource.Operations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierReleaseCallerSource.Operations

/-- info: 'NavierReleaseCallerSource.nativeSelectionError' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierReleaseCallerSource.nativeSelectionError

/-- info: 'NavierReleaseCallerSource.selectionError' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierReleaseCallerSource.selectionError

/-- info: 'NavierReleaseCallerSource.nativeSelection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierReleaseCallerSource.nativeSelection

/-- info: 'NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare

/-- info: 'NavierReleaseCallerSource.hybrid.release.deposit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierReleaseCallerSource.hybrid.release.deposit

/-- info: 'NavierReleaseCallerSource.hybrid.Simulation.check_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierReleaseCallerSource.hybrid.Simulation.check_state

/-- info: 'Navier.SourceProofs.PublicRelease.RefusalExecution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.RefusalExecution

/-- info: 'Navier.SourceProofs.PublicRelease.refusal_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicRelease.refusal_returned
