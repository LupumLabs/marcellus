import Navier.Release.AuditedPreparation

/-! Installation preserves the report and returns the actual updated borrowed owner. -/

open Aeneas Aeneas.Std Result
open NavierAuditedSource NavierAuditedSource.hybrid.audit
open Navier.ReleaseProofs (installedOwner)

namespace Navier.SourceProofs.AuditedRelease

def installedAudit (pending : PreparedAuditedRelease) (remaining : Std.U64) : PreparedAuditedRelease :=
  { pending with prepared := installedOwner pending.prepared remaining }

theorem commit_installs (pending : PreparedAuditedRelease)
    (available : 0 < pending.prepared.firing.state.remaining.val) :
    ∃ remaining, remaining.val + 1 = pending.prepared.firing.state.remaining.val ∧
      PreparedAuditedRelease.commit pending = ok
        ((pending.prepared.state, pending.prepared.acceptance, pending.audit), installedAudit pending remaining) := by
  obtain ⟨remaining, debit, installed⟩ := Navier.ReleaseProofs.commit_installs_candidate pending.prepared available
  refine ⟨remaining, debit, ?_⟩
  simp! only [PreparedAuditedRelease.commit, commit_shared, installed, bind_tc_ok]
  rfl

theorem commit_resumes (prepared : hybrid.PreparedRelease) (length : F64)
    (budget : reference.release.audit.AuditBudget) (pending : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : reference.release.audit.AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Ok pending, back, next))
    (available : 0 < prepared.firing.state.remaining.val) :
    ∃ remaining, remaining.val + 1 = prepared.firing.state.remaining.val ∧
      PreparedAuditedRelease.commit pending = ok
        ((prepared.state, prepared.acceptance, pending.audit), installedAudit pending remaining) ∧
      back (.Ok (installedAudit pending remaining)) = installedOwner prepared remaining ∧
      next.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨debit, same, backward, _⟩ := prepare_evidence prepared length budget pending back next actual
  obtain ⟨remaining, firing_debit, installed⟩ := commit_installs pending (by simpa only [same] using available)
  refine ⟨remaining, by simpa only [same] using firing_debit,
    by simpa only [same] using installed, ?_, debit⟩
  simp only [backward, resumeOwner, installedAudit, same, installedOwner]

theorem prepare_distance (prepared : hybrid.PreparedRelease) (length : F64)
    (budget : reference.release.audit.AuditBudget) (pending : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : reference.release.audit.AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Ok pending, back, next)) :
    ∃ (particle : hybrid.Particle) (words : reference.release.audit.Words)
      (valid : ReleaseAudit.InputAdmitted words),
      prepared.state.particle = some particle ∧
      words = inputWords (alloc.vec.Vec.deref prepared.state.dissolved)
        (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle ∧
      ReleaseAudit.words pending.audit = ok words ∧
      let subject := ReleaseAudit.wordSubject words valid
      (ReleaseAudit.residualValue ⟨words, pending.audit.scaled_length, pending.audit.numerator⟩ : ℝ) =
        Endpoint.distance (fun i => (Endpoint.decode (subject.candidate i).val : ℝ))
          ((subject.lattice.grid.barycentric subject.lattice.point).reset
            (subject.lattice.stockValue (Word.magnitude words.stock))
            (fun i => (Endpoint.decode (subject.source i).val : ℝ))) := by
  obtain ⟨_, _, _, particle, residual, retained, _, read, words_eq, length_eq, numerator_eq, evaluated⟩ :=
    prepare_evidence prepared length budget pending back next actual
  obtain ⟨valid, distance⟩ := ReleaseAudit.evaluate_distance _ _ _ _ evaluated
  refine ⟨particle, residual.words, valid, retained, words_eq, read, ?_⟩
  simpa only [length_eq, numerator_eq] using distance

end Navier.SourceProofs.AuditedRelease

/-- info: 'Navier.SourceProofs.AuditedRelease.installedAudit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.installedAudit

/-- info: 'Navier.SourceProofs.AuditedRelease.commit_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.commit_installs

/-- info: 'Navier.SourceProofs.AuditedRelease.commit_resumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.commit_resumes

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_distance
