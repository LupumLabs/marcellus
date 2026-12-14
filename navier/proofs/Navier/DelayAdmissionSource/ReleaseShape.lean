import Navier.StateAdmissionSource.Shape
import Navier.Release.PublicCaller

/-! Shape admission for the actual public release graph with its native deposit slot. -/

open Aeneas Aeneas.Std Result
open NavierReleaseCallerSource NavierReleaseCallerSource.hybrid

namespace Navier.ReleaseAdmissionShape

variable [NavierSource.PublicTypes] [NavierStateAdmissionSource.MeasuredOperations]

/-- Preserve native deposition and bind admission to the translated checker body. -/
@[reducible] def checkedOperations (base : Operations) : Operations :=
  { base with check := NavierStateAdmissionSource.hybrid.Simulation.check_state }

theorem checked_deposit (base : Operations) :
    (checkedOperations base).deposit = base.deposit := rfl

theorem checked_check (base : Operations) :
    (checkedOperations base).check =
      NavierStateAdmissionSource.hybrid.Simulation.check_state := rfl

/-- A returned candidate retains the actual check and its exact model cell count. -/
theorem successful_prepare_checked
    (base : Operations) (source : Simulation) (prepared : PreparedRelease)
    (back : Navier.SourceProofs.PublicRelease.Preparation → Simulation)
    (actual : @Simulation.prepare_release _ (checkedOperations base) source =
      ok (.Ok prepared, back)) :
    NavierStateAdmissionSource.hybrid.Simulation.check_state
      source.model source.initial_inventory source.tolerance prepared.candidate
      (.Release source.state.time) = ok (.Ok prepared.acceptance) ∧
      prepared.candidate.dissolved.val.length = source.model.cells.val := by
  letI : Operations := checkedOperations base
  obtain ⟨execution⟩ :=
    Navier.SourceProofs.PublicRelease.prepare_returned source prepared back actual
  have candidate_eq : prepared.candidate =
      Navier.ReleaseConstruction.candidate source.state execution.dissolved :=
    congrArg (fun value : PreparedRelease => value.candidate) execution.owner
  have checked : NavierStateAdmissionSource.hybrid.Simulation.check_state
      source.model source.initial_inventory source.tolerance prepared.candidate
      (.Release source.state.time) = ok (.Ok prepared.acceptance) := by
    rw [candidate_eq]
    exact execution.checked
  exact ⟨checked, Navier.StateAdmissionShape.successful_check_state_shape
    source.model source.initial_inventory source.tolerance prepared.candidate
    (.Release source.state.time) prepared.acceptance checked⟩

theorem successful_prepare_shape
    (base : Operations) (source : Simulation) (prepared : PreparedRelease)
    (back : Navier.SourceProofs.PublicRelease.Preparation → Simulation)
    (actual : @Simulation.prepare_release _ (checkedOperations base) source =
      ok (.Ok prepared, back)) :
    prepared.candidate.dissolved.val.length = source.model.cells.val :=
  (successful_prepare_checked base source prepared back actual).2

/-- The successful public audit packages the same shape-admitted candidate. -/
theorem successful_audited_shape
    (base : Operations) (source : Simulation)
    (budget : Navier.SourceProofs.PublicRelease.Budget)
    (pending : audit.PreparedAuditedRelease)
    (back : Navier.SourceProofs.PublicRelease.Audited → Simulation)
    (next : Navier.SourceProofs.PublicRelease.Budget)
    (actual : @audit.Simulation.prepare_release_audited _ (checkedOperations base)
      source budget = ok (.Ok pending, back, next)) :
    pending.prepared.candidate.dissolved.val.length = source.model.cells.val := by
  letI : Operations := checkedOperations base
  obtain ⟨execution⟩ :=
    Navier.SourceProofs.PublicRelease.returned source budget pending back next actual
  have shaped := successful_prepare_shape base source execution.prepared
    execution.prepareBack execution.prepared_call
  have audited := execution.audit_call
  rw [Navier.SourceProofs.PublicRelease.audit_shared] at audited
  obtain ⟨_, same, _⟩ :=
    Navier.SourceProofs.AuditedRelease.prepare_evidence _ _ _ _ _ _ audited
  simpa only [same] using shaped

/-- Actual audited commit and resumption install the admitted candidate and same model. -/
theorem successful_commit_shape
    (base : Operations) (source : Simulation)
    (budget : Navier.SourceProofs.PublicRelease.Budget)
    (pending : audit.PreparedAuditedRelease)
    (back : Navier.SourceProofs.PublicRelease.Audited → Simulation)
    (next : Navier.SourceProofs.PublicRelease.Budget)
    (actual : @audit.Simulation.prepare_release_audited _ (checkedOperations base)
      source budget = ok (.Ok pending, back, next)) :
    ∃ remaining, remaining.val + 1 = source.gate.state.remaining.val ∧
      next.remaining.val + 1 = budget.remaining.val ∧
      NavierAuditedSource.hybrid.audit.PreparedAuditedRelease.commit pending = ok
        ((source.state, pending.prepared.acceptance, pending.audit),
          Navier.SourceProofs.AuditedRelease.installedAudit pending remaining) ∧
      back (.Ok (Navier.SourceProofs.AuditedRelease.installedAudit pending remaining)) =
        { source with
          gate := { source.gate with state :=
            (Navier.SourceProofs.AuditedRelease.installedAudit pending remaining).prepared.firing.state }
          state := pending.prepared.candidate } ∧
      (back (.Ok (Navier.SourceProofs.AuditedRelease.installedAudit pending remaining))).model =
        source.model ∧
      (back (.Ok (Navier.SourceProofs.AuditedRelease.installedAudit pending remaining))).state.dissolved.val.length =
        (back (.Ok (Navier.SourceProofs.AuditedRelease.installedAudit pending remaining))).model.cells.val := by
  letI : Operations := checkedOperations base
  have shaped := successful_audited_shape base source budget pending back next actual
  obtain ⟨remaining, debit, auditDebit, committed, resumed⟩ :=
    Navier.SourceProofs.PublicRelease.commit_returns_owner source budget pending back next actual
  refine ⟨remaining, debit, auditDebit, committed, resumed, ?_, ?_⟩
  · rw [resumed]
  · rw [resumed]
    exact shaped

/-- The actual cancellation continuation preserves an already shaped source state. -/
theorem cancellation_preserves_shape
    (base : Operations) (source : Simulation)
    (budget : Navier.SourceProofs.PublicRelease.Budget)
    (pending : audit.PreparedAuditedRelease)
    (back : Navier.SourceProofs.PublicRelease.Audited → Simulation)
    (next : Navier.SourceProofs.PublicRelease.Budget)
    (actual : @audit.Simulation.prepare_release_audited _ (checkedOperations base)
      source budget = ok (.Ok pending, back, next))
    (shaped : source.state.dissolved.val.length = source.model.cells.val) :
    ∃ scratch, back (.Ok pending) =
      { source with gate := { source.gate with state :=
        { source.gate.state with candidate := scratch } } } ∧
      (back (.Ok pending)).model = source.model ∧
      (back (.Ok pending)).state = source.state ∧
      (back (.Ok pending)).state.dissolved.val.length =
        (back (.Ok pending)).model.cells.val ∧
      next.remaining.val + 1 = budget.remaining.val := by
  letI : Operations := checkedOperations base
  obtain ⟨scratch, resumed, debit⟩ :=
    Navier.SourceProofs.PublicRelease.cancellation_returns_owner source budget pending back next actual
  refine ⟨scratch, resumed, ?_, ?_, ?_, debit⟩
  · rw [resumed]
  · rw [resumed]
  · rw [resumed]
    exact shaped

end Navier.ReleaseAdmissionShape

/-- info: 'Navier.ReleaseAdmissionShape.checked_deposit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseAdmissionShape.checked_deposit

/-- info: 'Navier.ReleaseAdmissionShape.checked_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseAdmissionShape.checked_check

/-- info: 'Navier.ReleaseAdmissionShape.successful_prepare_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseAdmissionShape.successful_prepare_checked

/-- info: 'Navier.ReleaseAdmissionShape.successful_prepare_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseAdmissionShape.successful_prepare_shape

/-- info: 'Navier.ReleaseAdmissionShape.successful_audited_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseAdmissionShape.successful_audited_shape

/-- info: 'Navier.ReleaseAdmissionShape.successful_commit_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseAdmissionShape.successful_commit_shape

/-- info: 'Navier.ReleaseAdmissionShape.cancellation_preserves_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseAdmissionShape.cancellation_preserves_shape
