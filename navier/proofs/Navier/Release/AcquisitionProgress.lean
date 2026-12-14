import Navier.Release.AuditProgress
import Navier.Release.AuditedPreparation

/-! The prepared release audit returns for every source, candidate and budget. -/

namespace Navier.SourceProofs.AuditedRelease

open Aeneas Aeneas.Std Result
open NavierAuditedSource NavierAuditedSource.hybrid.audit
open NavierAuditedSource.reference.release.audit

theorem capture_total (source candidate : Slice F64) (length : F64) (particle : Option hybrid.Particle) :
    ∃ decision, Snapshot.capture source candidate length particle = ok decision := by
  by_cases dimensions : 3 ≤ source.val.length ∧ source.val.length ≤ 64
  · by_cases shape : candidate.val.length = source.val.length
    · cases particle with
      | none => exact ⟨_, capture_missing source candidate length dimensions.1 dimensions.2 shape⟩
      | some particle =>
        obtain ⟨snapshot, captured, _⟩ := capture_admitted source candidate length particle dimensions.1 dimensions.2 shape
        exact ⟨.Ok snapshot, captured⟩
    · exact ⟨_, capture_shape source candidate length particle dimensions.1 dimensions.2 shape⟩
  · exact ⟨_, capture_dimension source candidate length particle (by omega)⟩

theorem prepare_total (prepared : hybrid.PreparedRelease) (length : F64) (budget : AuditBudget) :
    ∃ decision back next, audit_prepared prepared length budget = ok (decision, back, next) := by
  by_cases empty : budget.remaining = 0#usize
  · exact ⟨_, _, _, prepare_exhausted prepared length budget empty⟩
  · obtain ⟨remaining, _, charged⟩ := ReleaseAudit.charge_available budget (by scalar_tac)
    have charged' : AuditBudget.charge budget = ok (.Ok ⟨()⟩, ⟨remaining⟩) := charged
    obtain ⟨decision, captured⟩ := capture_total (alloc.vec.Vec.deref prepared.state.dissolved)
      (alloc.vec.Vec.deref prepared.candidate.dissolved) length prepared.state.particle
    cases decision with
    | Err error => exact ⟨_, _, _, prepare_snapshot_refused prepared length budget ⟨remaining⟩ ⟨()⟩ error charged' captured⟩
    | Ok snapshot =>
      obtain ⟨_, _, _, particle, _, _, read⟩ := capture_returned _ _ _ _ _ captured
      obtain ⟨result, evaluated⟩ := ReleaseAudit.attempt_total ⟨()⟩ (inputWords
        (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved) length particle)
      cases result with
      | Err error => exact ⟨_, _, _, prepare_evaluation_refused prepared length budget ⟨remaining⟩ ⟨()⟩ snapshot _ error charged' captured read evaluated⟩
      | Ok residual => exact ⟨_, _, _, prepare_success prepared length budget ⟨remaining⟩ ⟨()⟩ snapshot _ residual charged' captured read evaluated⟩

end Navier.SourceProofs.AuditedRelease

/-- info: 'Navier.SourceProofs.AuditedRelease.capture_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.AuditedRelease.capture_total

/-- info: 'Navier.SourceProofs.AuditedRelease.prepare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.AuditedRelease.prepare_total
