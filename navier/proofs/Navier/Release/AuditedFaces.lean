import Navier.Release.AuditedCommit
import Navier.Spatial.Faces

/-! The returned release audit bounds face readouts of the candidate it installs. -/

open Aeneas Aeneas.Std Result
open NavierAuditedSource NavierAuditedSource.hybrid.audit
open Navier.ReleaseProofs (installedOwner)

namespace Navier.SourceProofs.AuditedRelease

def FaceEvidence (report : ReleaseAudit) (words : reference.release.audit.Words)
    (valid : ReleaseAudit.InputAdmitted words) : Prop :=
  let subject := ReleaseAudit.wordSubject words valid
  subject.lattice.grid.FaceBounds
    (fun i => (Endpoint.decode (subject.candidate i).val : ℝ))
    ((subject.lattice.grid.barycentric subject.lattice.point).reset
      (subject.lattice.stockValue (Word.magnitude words.stock))
      (fun i => (Endpoint.decode (subject.source i).val : ℝ)))
    (ReleaseAudit.residualValue ⟨words, report.scaled_length, report.numerator⟩ : ℝ)

theorem prepare_faces (prepared : hybrid.PreparedRelease) (length : F64)
    (budget : reference.release.audit.AuditBudget) (pending : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : reference.release.audit.AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Ok pending, back, next)) :
    ∃ (particle : hybrid.Particle) (words : reference.release.audit.Words)
      (valid : ReleaseAudit.InputAdmitted words),
      prepared.state.particle = some particle ∧
      words = inputWords (alloc.vec.Vec.deref prepared.state.dissolved)
        (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle ∧
      ReleaseAudit.words pending.audit = ok words ∧ FaceEvidence pending.audit words valid := by
  obtain ⟨particle, words, valid, retained, same, read, distance⟩ :=
    prepare_distance prepared length budget pending back next actual
  refine ⟨particle, words, valid, retained, same, read, ?_⟩
  dsimp only [FaceEvidence]
  rw [distance]
  exact Spatial.Grid.face_bounds _ _ _

theorem commit_faces (prepared : hybrid.PreparedRelease) (length : F64)
    (budget : reference.release.audit.AuditBudget) (pending : PreparedAuditedRelease)
    (back : core.result.Result PreparedAuditedRelease AuditedReleaseError → hybrid.PreparedRelease)
    (next : reference.release.audit.AuditBudget)
    (actual : audit_prepared prepared length budget = ok (.Ok pending, back, next))
    (available : 0 < prepared.firing.state.remaining.val) :
    ∃ remaining, remaining.val + 1 = prepared.firing.state.remaining.val ∧
      PreparedAuditedRelease.commit pending = ok
        ((prepared.state, prepared.acceptance, pending.audit), installedAudit pending remaining) ∧
      back (.Ok (installedAudit pending remaining)) = installedOwner prepared remaining ∧
      next.remaining.val + 1 = budget.remaining.val ∧
      ∃ (particle : hybrid.Particle) (words : reference.release.audit.Words)
        (valid : ReleaseAudit.InputAdmitted words),
        prepared.state.particle = some particle ∧
        words = inputWords (alloc.vec.Vec.deref prepared.state.dissolved)
          (alloc.vec.Vec.deref (back (.Ok (installedAudit pending remaining))).state.dissolved)
          length particle ∧
        ReleaseAudit.words pending.audit = ok words ∧ FaceEvidence pending.audit words valid := by
  obtain ⟨remaining, firing, committed, resumed, debit⟩ :=
    commit_resumes prepared length budget pending back next actual available
  obtain ⟨particle, words, valid, retained, same, read, faces⟩ :=
    prepare_faces prepared length budget pending back next actual
  refine ⟨remaining, firing, committed, resumed, debit, particle, words, valid, retained, ?_, read, faces⟩
  simpa only [resumed, installedOwner] using same

end Navier.SourceProofs.AuditedRelease

/-- info: 'Navier.SourceProofs.AuditedRelease.FaceEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.FaceEvidence

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_faces

/-- info: 'Navier.SourceProofs.AuditedRelease.commit_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.commit_faces
