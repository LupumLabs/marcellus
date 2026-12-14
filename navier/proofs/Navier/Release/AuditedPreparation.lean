import Navier.Release.Snapshot
import Navier.Release.AuditEvaluation
import Navier.ReleaseCommit

/-! The consuming production helper connects the exact charge, capture and evaluator returns. -/

open Aeneas Aeneas.Std Result WP
open NavierAuditedSource NavierAuditedSource.hybrid.audit
open NavierAuditedSource.reference.release.audit

namespace Navier.SourceProofs.AuditedRelease

theorem charge_shared : AuditBudget.charge = NavierArithmeticSource.reference.release.audit.AuditBudget.charge := rfl

theorem evaluation_shared : AuditAttempt.evaluate = NavierArithmeticSource.reference.release.audit.AuditAttempt.evaluate := rfl

theorem commit_shared : hybrid.PreparedRelease.commit = NavierReleaseSource.hybrid.PreparedRelease.commit := rfl

theorem clone_register {limbs : Std.Usize} (value : reference.Register limbs) :
    reference.Register.Insts.CoreCloneClone.clone value = ok value := by
  exact Navier.SourceProofs.Arithmetic.clone_spec value

/-- Only the borrowed physical state and firing owner flow back to the caller. -/
def resumeOwner (prepared : hybrid.PreparedRelease)
    (returned : core.result.Result PreparedAuditedRelease AuditedReleaseError) : hybrid.PreparedRelease :=
  match returned with
  | .Ok next => { prepared with firing := next.prepared.firing, state := next.prepared.state }
  | .Err _ => prepared

def packaged (prepared : hybrid.PreparedRelease) (snapshot : Snapshot) (residual : Residual) :
    PreparedAuditedRelease :=
  ⟨prepared, ⟨snapshot, residual.scaled_length, residual.numerator⟩⟩

theorem prepare_exhausted (prepared : hybrid.PreparedRelease) (length : F64) (budget : AuditBudget)
    (empty : budget.remaining = 0#usize) :
    audit_prepared prepared length budget = ok (.Err (.Audit .Exhausted), fun _ => prepared, budget) := by
  simp! only [audit_prepared, charge_shared, ReleaseAudit.charge_exhausted budget empty, bind_tc_ok]

theorem prepare_snapshot_refused (prepared : hybrid.PreparedRelease) (length : F64)
    (budget next : AuditBudget) (attempt : AuditAttempt) (error : AuditedReleaseError)
    (charged : AuditBudget.charge budget = ok (.Ok attempt, next))
    (refused : Snapshot.capture (alloc.vec.Vec.deref prepared.state.dissolved)
      (alloc.vec.Vec.deref prepared.candidate.dissolved) length prepared.state.particle = ok (.Err error)) :
    audit_prepared prepared length budget = ok (.Err error, fun _ => prepared, next) := by
  simp! only [audit_prepared, charged, bind_tc_ok, refused]

theorem prepare_evaluation_refused (prepared : hybrid.PreparedRelease) (length : F64)
    (budget next : AuditBudget) (attempt : AuditAttempt) (snapshot : Snapshot)
    (words : Words) (error : AuditError)
    (charged : AuditBudget.charge budget = ok (.Ok attempt, next))
    (captured : Snapshot.capture (alloc.vec.Vec.deref prepared.state.dissolved)
      (alloc.vec.Vec.deref prepared.candidate.dissolved) length prepared.state.particle = ok (.Ok snapshot))
    (read : Snapshot.words snapshot = ok words)
    (evaluated : AuditAttempt.evaluate attempt words = ok (.Err error)) :
    audit_prepared prepared length budget = ok (.Err (.Audit error), fun _ => prepared, next) := by
  simp! only [audit_prepared, charged, bind_tc_ok, captured, read, evaluated]

theorem prepare_success (prepared : hybrid.PreparedRelease) (length : F64)
    (budget next : AuditBudget) (attempt : AuditAttempt) (snapshot : Snapshot)
    (words : Words) (residual : Residual)
    (charged : AuditBudget.charge budget = ok (.Ok attempt, next))
    (captured : Snapshot.capture (alloc.vec.Vec.deref prepared.state.dissolved)
      (alloc.vec.Vec.deref prepared.candidate.dissolved) length prepared.state.particle = ok (.Ok snapshot))
    (read : Snapshot.words snapshot = ok words)
    (evaluated : AuditAttempt.evaluate attempt words = ok (.Ok residual)) :
    audit_prepared prepared length budget =
      ok (.Ok (packaged prepared snapshot residual), resumeOwner prepared, next) := by
  simp! only [audit_prepared, charged, bind_tc_ok, captured, read, evaluated,
    Residual.impl.scaled_length, Residual.impl.numerator, clone_register]
  apply congrArg Result.ok
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext returned
    cases returned with
    | Err error => rfl
    | Ok owner => cases owner; rfl
  · rfl

/-- The witness records calls made by this execution and its returned backward owner. -/
structure Execution (prepared : hybrid.PreparedRelease) (length : F64) (budget : AuditBudget)
    (returned : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : AuditBudget) where
  attempt : AuditAttempt
  snapshot : Snapshot
  words : Words
  residual : Residual
  charged : AuditBudget.charge budget = ok (.Ok attempt, next)
  captured : Snapshot.capture (alloc.vec.Vec.deref prepared.state.dissolved)
    (alloc.vec.Vec.deref prepared.candidate.dissolved) length prepared.state.particle = ok (.Ok snapshot)
  read : Snapshot.words snapshot = ok words
  evaluated : AuditAttempt.evaluate attempt words = ok (.Ok residual)
  packaged_eq : returned = packaged prepared snapshot residual
  back_eq : back = resumeOwner prepared

theorem prepare_returned (prepared : hybrid.PreparedRelease) (length : F64) (budget : AuditBudget)
    (returned : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Ok returned, back, next)) :
    Nonempty (Execution prepared length budget returned back next) := by
  cases charged : AuditBudget.charge budget with
  | fail error => simp only [audit_prepared, charged, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [audit_prepared, charged, bind_tc_div, reduceCtorEq] at actual
  | ok pair =>
    obtain ⟨result, remaining⟩ := pair
    cases result with
    | Err error => simp! only [audit_prepared, charged, bind_tc_ok, Result.ok.injEq,
        Prod.mk.injEq, reduceCtorEq, false_and] at actual
    | Ok attempt =>
      cases captured : Snapshot.capture (alloc.vec.Vec.deref prepared.state.dissolved)
          (alloc.vec.Vec.deref prepared.candidate.dissolved) length prepared.state.particle with
      | fail error => simp! only [audit_prepared, charged, bind_tc_ok, captured, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [audit_prepared, charged, bind_tc_ok, captured, bind_tc_div, reduceCtorEq] at actual
      | ok result =>
        cases result with
        | Err error =>
          rw [prepare_snapshot_refused prepared length budget remaining attempt error charged captured] at actual
          cases actual
        | Ok snapshot =>
          obtain ⟨_, _, _, particle, _, _, read⟩ := capture_returned _ _ _ _ _ captured
          cases evaluated : AuditAttempt.evaluate attempt (inputWords
              (alloc.vec.Vec.deref prepared.state.dissolved)
              (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle) with
          | fail error => simp! only [audit_prepared, charged, bind_tc_ok, captured, read,
              evaluated, bind_tc_fail, reduceCtorEq] at actual
          | div => simp! only [audit_prepared, charged, bind_tc_ok, captured, read,
              evaluated, bind_tc_div, reduceCtorEq] at actual
          | ok result =>
            cases result with
            | Err error =>
              rw [prepare_evaluation_refused prepared length budget remaining attempt snapshot _ error
                charged captured read evaluated] at actual
              cases actual
            | Ok residual =>
              rw [prepare_success prepared length budget remaining attempt snapshot _ residual
                charged captured read evaluated] at actual
              have same := Result.ok.inj actual
              obtain ⟨result_eq, rest⟩ := Prod.mk.inj same
              obtain ⟨back_eq, next_eq⟩ := Prod.mk.inj rest
              cases next_eq
              exact ⟨⟨attempt, snapshot, _, residual, charged, captured, read, evaluated,
                (core.result.Result.Ok.inj result_eq).symm, back_eq.symm⟩⟩

theorem prepare_evidence (prepared : hybrid.PreparedRelease) (length : F64) (budget : AuditBudget)
    (returned : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Ok returned, back, next)) :
    next.remaining.val + 1 = budget.remaining.val ∧ returned.prepared = prepared ∧
    back = resumeOwner prepared ∧
    ∃ particle residual,
      prepared.state.particle = some particle ∧
      Captured (alloc.vec.Vec.deref prepared.state.dissolved)
        (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle returned.audit.snapshot ∧
      ReleaseAudit.words returned.audit = ok residual.words ∧
      residual.words = inputWords (alloc.vec.Vec.deref prepared.state.dissolved)
        (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle ∧
      returned.audit.scaled_length = residual.scaled_length ∧
      returned.audit.numerator = residual.numerator ∧
      NavierArithmeticSource.reference.release.audit.evaluate residual.words budget = ok (.Ok residual, next) := by
  obtain ⟨execution⟩ := prepare_returned prepared length budget returned back next actual
  obtain ⟨_, _, _, particle, retained, captured, read⟩ := capture_returned _ _ _ _ _ execution.captured
  have exact_words : execution.words = inputWords (alloc.vec.Vec.deref prepared.state.dissolved)
      (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle :=
    Result.ok.inj (execution.read.symm.trans read)
  have evaluated : NavierArithmeticSource.reference.release.audit.evaluate execution.words budget =
      ok (.Ok execution.residual, next) := by
    rw [ReleaseAudit.charged_evaluation execution.words budget next execution.attempt
      (by simpa only [charge_shared] using execution.charged), ← evaluation_shared, execution.evaluated]
    rfl
  obtain ⟨debit, same_words, _⟩ := ReleaseAudit.successful_return _ _ _ _ evaluated
  refine ⟨debit, ?_, execution.back_eq, particle, execution.residual, retained, ?_, ?_,
    same_words.trans exact_words, ?_, ?_, ?_⟩
  · simp only [execution.packaged_eq, packaged]
  · simpa only [execution.packaged_eq, packaged] using captured
  · simp only [execution.packaged_eq, packaged, ReleaseAudit.words, execution.read, same_words]
  · simp only [execution.packaged_eq, packaged]
  · simp only [execution.packaged_eq, packaged]
  · simpa only [same_words] using evaluated

theorem prepare_refused (prepared : hybrid.PreparedRelease) (length : F64) (budget : AuditBudget)
    (error : AuditedReleaseError)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Err error, back, next)) :
    back = (fun _ => prepared) ∧
      ((budget.remaining = 0#usize ∧ next = budget ∧ error = .Audit .Exhausted) ∨
        next.remaining.val + 1 = budget.remaining.val) := by
  by_cases empty : budget.remaining = 0#usize
  · rw [prepare_exhausted prepared length budget empty] at actual
    have ⟨error_eq, rest⟩ := Prod.mk.inj (Result.ok.inj actual)
    have ⟨back_eq, next_eq⟩ := Prod.mk.inj rest
    exact ⟨back_eq.symm, Or.inl ⟨empty, next_eq.symm, (core.result.Result.Err.inj error_eq).symm⟩⟩
  · have available : 0 < budget.remaining.val := by scalar_tac
    obtain ⟨remaining, debit, charged⟩ := ReleaseAudit.charge_available budget available
    have charge : AuditBudget.charge budget = ok (.Ok ⟨()⟩, ⟨remaining⟩) := charged
    cases captured : Snapshot.capture (alloc.vec.Vec.deref prepared.state.dissolved)
        (alloc.vec.Vec.deref prepared.candidate.dissolved) length prepared.state.particle with
    | fail failure => simp! only [audit_prepared, charge, bind_tc_ok, captured, bind_tc_fail, reduceCtorEq] at actual
    | div => simp! only [audit_prepared, charge, bind_tc_ok, captured, bind_tc_div, reduceCtorEq] at actual
    | ok result =>
      cases result with
      | Err refused =>
        rw [prepare_snapshot_refused prepared length budget ⟨remaining⟩ ⟨()⟩ refused charge captured] at actual
        have rest := (Prod.mk.inj (Result.ok.inj actual)).2
        have ⟨back_eq, next_eq⟩ := Prod.mk.inj rest
        exact ⟨back_eq.symm, Or.inr (by simpa only [← next_eq] using debit)⟩
      | Ok snapshot =>
        obtain ⟨_, _, _, particle, _, _, read⟩ := capture_returned _ _ _ _ _ captured
        cases evaluated : AuditAttempt.evaluate ⟨()⟩ (inputWords
            (alloc.vec.Vec.deref prepared.state.dissolved)
            (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle) with
        | fail failure => simp! only [audit_prepared, charge, bind_tc_ok, captured, read,
            evaluated, bind_tc_fail, reduceCtorEq] at actual
        | div => simp! only [audit_prepared, charge, bind_tc_ok, captured, read,
            evaluated, bind_tc_div, reduceCtorEq] at actual
        | ok result =>
          cases result with
          | Err refused =>
            rw [prepare_evaluation_refused prepared length budget ⟨remaining⟩ ⟨()⟩ snapshot _ refused
              charge captured read evaluated] at actual
            have rest := (Prod.mk.inj (Result.ok.inj actual)).2
            have ⟨back_eq, next_eq⟩ := Prod.mk.inj rest
            exact ⟨back_eq.symm, Or.inr (by simpa only [← next_eq] using debit)⟩
          | Ok residual =>
            rw [prepare_success prepared length budget ⟨remaining⟩ ⟨()⟩ snapshot _ residual
              charge captured read evaluated] at actual
            cases actual

theorem prepare_cancelled (prepared : hybrid.PreparedRelease) (length : F64) (budget : AuditBudget)
    (pending : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Ok pending, back, next)) :
    back (.Ok pending) = prepared ∧ next.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨debit, same, backward, _⟩ := prepare_evidence prepared length budget pending back next actual
  exact ⟨by simp only [backward, resumeOwner, same], debit⟩

end Navier.SourceProofs.AuditedRelease

/-- info: 'Navier.SourceProofs.AuditedRelease.charge_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.charge_shared

/-- info: 'Navier.SourceProofs.AuditedRelease.evaluation_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.evaluation_shared

/-- info: 'Navier.SourceProofs.AuditedRelease.commit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.commit_shared

/-- info: 'Navier.SourceProofs.AuditedRelease.clone_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.clone_register

/-- info: 'Navier.SourceProofs.AuditedRelease.resumeOwner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.resumeOwner

/-- info: 'Navier.SourceProofs.AuditedRelease.packaged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.packaged

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_exhausted

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_snapshot_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_snapshot_refused

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_evaluation_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_evaluation_refused

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_success

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_returned

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_evidence

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_refused

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_cancelled
