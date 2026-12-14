import Navier.Release.PublicCaller

/-! The complete Rust release call retains the installed owner and its audited candidate. -/

open Aeneas Aeneas.Std Result
open NavierReleaseCallerSource NavierReleaseCallerSource.hybrid

namespace Navier.SourceProofs.CommittedRelease

variable [NavierSource.PublicTypes] [Operations]

abbrev Receipt := State × Acceptance × audit.ReleaseAudit

omit [NavierSource.PublicTypes] [Operations] in
theorem commit_shared : audit.PreparedAuditedRelease.commit =
    NavierAuditedSource.hybrid.audit.PreparedAuditedRelease.commit := rfl

def resume (pending installed : audit.PreparedAuditedRelease) : audit.PreparedAuditedRelease :=
  { pending with prepared := { pending.prepared with
      firing := installed.prepared.firing, state := installed.prepared.state } }

omit [NavierSource.PublicTypes] [Operations] in
theorem resume_installed (pending : audit.PreparedAuditedRelease) (remaining : Std.U64) :
    resume pending (AuditedRelease.installedAudit pending remaining) =
      AuditedRelease.installedAudit pending remaining := rfl

/-- An ordinary return retains either the successful preparation or its original refusal. -/
inductive Returned (source : Simulation) (budget : PublicRelease.Budget) :
    core.result.Result Receipt audit.AuditedReleaseError → Simulation → PublicRelease.Budget → Type where
  | installed (pending : audit.PreparedAuditedRelease) (back : PublicRelease.Audited → Simulation)
      (next : PublicRelease.Budget) (remaining : Std.U64)
      (prepared : audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next))
      (firing : remaining.val + 1 = source.gate.state.remaining.val)
      (charged : next.remaining.val + 1 = budget.remaining.val)
      (frame : back (.Ok (AuditedRelease.installedAudit pending remaining)) =
        { source with
          gate := { source.gate with state := (AuditedRelease.installedAudit pending remaining).prepared.firing.state }
          state := pending.prepared.candidate }) :
      Returned source budget (.Ok (source.state, pending.prepared.acceptance, pending.audit))
        (back (.Ok (AuditedRelease.installedAudit pending remaining))) next
  | refused (error : audit.AuditedReleaseError) (back : PublicRelease.Audited → Simulation)
      (next : PublicRelease.Budget)
      (prepared : audit.Simulation.prepare_release_audited source budget = ok (.Err error, back, next)) :
      Returned source budget (.Err error) (back (.Err error)) next

theorem returned (source target : Simulation) (budget next : PublicRelease.Budget)
    (result : core.result.Result Receipt audit.AuditedReleaseError)
    (actual : audit.Simulation.release_audited source budget = ok (result, target, next)) :
    Nonempty (Returned source budget result target next) := by
  cases prepared : audit.Simulation.prepare_release_audited source budget with
  | fail error => simp! only [audit.Simulation.release_audited, prepared, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [audit.Simulation.release_audited, prepared, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨outcome, back, after⟩ := tuple
    cases outcome with
    | Err error =>
      simp! only [audit.Simulation.release_audited, prepared, bind_tc_ok,
        Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl, rfl⟩ := actual
      exact ⟨.refused error back after prepared⟩
    | Ok pending =>
      obtain ⟨remaining, firing, charged, committed, frame⟩ :=
        PublicRelease.commit_returns_owner source budget pending back after prepared
      simp! only [audit.Simulation.release_audited, prepared, bind_tc_ok, commit_shared,
        committed, Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨receipt, owner, credit⟩ := actual
      have resumed := resume_installed pending remaining
      change back (.Ok (resume pending (AuditedRelease.installedAudit pending remaining))) = target at owner
      rw [resumed] at owner
      subst target
      subst next
      subst result
      exact ⟨.installed pending back after remaining prepared firing charged frame⟩

theorem installed (source target : Simulation) (budget next : PublicRelease.Budget) (receipt : Receipt)
    (actual : audit.Simulation.release_audited source budget = ok (.Ok receipt, target, next)) :
    ∃ pending : audit.PreparedAuditedRelease, ∃ back : PublicRelease.Audited → Simulation,
      audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next) ∧
      receipt = (source.state, pending.prepared.acceptance, pending.audit) ∧
      target.state = pending.prepared.candidate ∧ target.model = source.model ∧
      target.budget = source.budget ∧
      target.gate.state.remaining.val + 1 = source.gate.state.remaining.val ∧
      next.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨run⟩ := returned source target budget next (.Ok receipt) actual
  cases run with
  | installed pending back next remaining prepared firing charged frame =>
    refine ⟨pending, back, prepared, rfl, ?_, ?_, ?_, ?_, charged⟩
    · rw [frame]
    · rw [frame]
    · rw [frame]
    · rw [frame]
      exact firing


end Navier.SourceProofs.CommittedRelease

/-- info: 'Navier.SourceProofs.CommittedRelease.commit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedRelease.commit_shared

/-- info: 'Navier.SourceProofs.CommittedRelease.resume_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedRelease.resume_installed

/-- info: 'Navier.SourceProofs.CommittedRelease.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedRelease.returned

/-- info: 'Navier.SourceProofs.CommittedRelease.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.CommittedRelease.installed
