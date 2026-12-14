import Navier.Release.SelectionProgress
import Navier.Release.Committed

/-! Release preparation, cancellation and installation preserve the gate's row widths. -/

open Aeneas Aeneas.Std Result
open NavierReleaseCallerSource NavierReleaseCallerSource.hybrid
open Navier.ReleasePreparation (Aligned Firing)

namespace Navier.SourceProofs.ReleaseGate

theorem selection_preserves (source : Navier.ReleasePreparation.Gate) (aligned : Aligned source)
    (decision : core.result.Result Firing NavierReleaseCallerSource.minerva.metis.petri.execution.PetriSelectionError)
    (back : PublicRelease.Restore)
    (actual : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source 0#usize = ok (decision, back)) :
    Aligned (back decision) ∧
      match decision with
      | .Err _ => True
      | .Ok firing => firing.state.marking = source.state.marking ∧
          firing.state.candidate.val.length = source.state.marking.val.length := by
  unfold NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare at actual
  cases called : _root_.minerva.metis.petri.execution.PetriExecution.prepare source 0#usize with
  | fail error => simp only [called, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [called, bind_tc_div, reduceCtorEq] at actual
  | ok pair =>
    obtain ⟨result, nativeBack⟩ := pair
    have preserved := Navier.ReleasePreparation.prepare_preserves source 0#usize aligned result nativeBack called
    cases result with
    | Ok firing =>
      simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      exact preserved
    | Err error =>
      simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      cases error <;> exact preserved

variable [NavierSource.PublicTypes] [Operations]

theorem preparation_cancelled (source : Simulation) (aligned : Aligned source.gate)
    (prepared : PreparedRelease) (back : PublicRelease.Preparation → Simulation)
    (actual : Simulation.prepare_release source = ok (.Ok prepared, back)) :
    Aligned (back (.Ok prepared)).gate := by
  obtain ⟨run⟩ := PublicRelease.prepare_returned source prepared back actual
  have preserved := (selection_preserves source.gate aligned _ run.gateBack run.selected).1
  have firing_eq := congrArg (fun value : PreparedRelease => value.firing) run.owner
  rw [run.backward]
  change Aligned (run.gateBack (.Ok prepared.firing))
  simpa only [firing_eq, ReleaseConstruction.owner] using preserved

theorem preparation_width (source : Simulation) (aligned : Aligned source.gate)
    (prepared : PreparedRelease) (back : PublicRelease.Preparation → Simulation)
    (actual : Simulation.prepare_release source = ok (.Ok prepared, back)) :
    prepared.firing.state.marking.val.length = source.gate.state.marking.val.length ∧
      prepared.firing.state.candidate.val.length = source.gate.state.marking.val.length := by
  obtain ⟨run⟩ := PublicRelease.prepare_returned source prepared back actual
  have widths := (selection_preserves source.gate aligned _ run.gateBack run.selected).2
  have firing_eq := congrArg (fun value : PreparedRelease => value.firing) run.owner
  rw [firing_eq]
  exact ⟨congrArg (fun value : alloc.vec.Vec Std.U64 => value.val.length) widths.1, widths.2⟩

theorem preparation_refused (source : Simulation) (aligned : Aligned source.gate)
    (error : HybridError) (back : PublicRelease.Preparation → Simulation)
    (actual : Simulation.prepare_release source = ok (.Err error, back)) :
    Aligned (back (.Err error)).gate := by
  cases selected : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize with
  | fail error => simp only [Simulation.prepare_release, selected, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [Simulation.prepare_release, selected, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨outcome, gateBack⟩ := tuple
    have preserved := (selection_preserves source.gate aligned outcome gateBack selected).1
    cases outcome with
    | Err refused =>
      simp! only [Simulation.prepare_release, selected, bind_tc_ok, Result.ok.injEq,
        Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      exact preserved
    | Ok firing =>
      cases built : release.prepare PublicRelease.depositCall PublicRelease.checkCall firing source.state
          source.model (source.model, source.initial_inventory, source.tolerance) with
      | fail error => simp! only [Simulation.prepare_release, selected, built, bind_tc_ok, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [Simulation.prepare_release, selected, built, bind_tc_ok, bind_tc_div, reduceCtorEq] at actual
      | ok tuple =>
        obtain ⟨outcome, bodyBack⟩ := tuple
        cases outcome with
        | Ok pending => simp! only [Simulation.prepare_release, selected, built, bind_tc_ok, Result.ok.injEq,
            Prod.mk.injEq, reduceCtorEq, false_and] at actual
        | Err refused =>
          have frame := Navier.ReleaseConstruction.refusal_restores PublicRelease.depositCall PublicRelease.checkCall
            firing source.state source.model (source.model, source.initial_inventory, source.tolerance)
            refused bodyBack (by simpa only [PublicRelease.preparation_shared] using built)
          simp! only [Simulation.prepare_release, selected, built, bind_tc_ok] at actual
          cases converted : HybridError.from_release refused with
          | fail error => simp only [converted, bind_tc_fail, reduceCtorEq] at actual
          | div => simp only [converted, bind_tc_div, reduceCtorEq] at actual
          | ok cause =>
            simp! only [converted, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
            obtain ⟨rfl, rfl⟩ := actual
            simpa only [frame] using preserved

theorem prepared_refused (source : Simulation) (aligned : Aligned source.gate)
    (budget next : PublicRelease.Budget) (error : audit.AuditedReleaseError)
    (back : PublicRelease.Audited → Simulation)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Err error, back, next)) :
    Aligned (back (.Err error)).gate := by
  obtain ⟨run⟩ := PublicRelease.refusal_returned source budget error back next actual
  cases run with
  | preparation cause prepareBack prepared => exact preparation_refused source aligned cause prepareBack prepared
  | audited prepared prepareBack error auditBack next prepared_call audit_call =>
    obtain ⟨backward, _⟩ := AuditedRelease.prepare_refused _ _ _ _ _ _
      (by simpa only [PublicRelease.audit_shared] using audit_call)
    simpa only [PublicRelease.resumeAudit, backward] using
      preparation_cancelled source aligned prepared prepareBack prepared_call

theorem prepared_cancelled (source : Simulation) (aligned : Aligned source.gate)
    (budget next : PublicRelease.Budget) (pending : audit.PreparedAuditedRelease)
    (back : PublicRelease.Audited → Simulation)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next)) :
    Aligned (back (.Ok pending)).gate := by
  obtain ⟨run⟩ := PublicRelease.returned source budget pending back next actual
  obtain ⟨restored, _⟩ := AuditedRelease.prepare_cancelled _ _ _ _ _ _
    (by simpa only [PublicRelease.audit_shared] using run.audit_call)
  simpa only [run.backward, PublicRelease.resumeAudit, restored] using
    preparation_cancelled source aligned run.prepared run.prepareBack run.prepared_call

theorem prepared_width (source : Simulation) (aligned : Aligned source.gate)
    (budget next : PublicRelease.Budget) (pending : audit.PreparedAuditedRelease)
    (back : PublicRelease.Audited → Simulation)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Ok pending, back, next)) :
    pending.prepared.firing.state.marking.val.length = source.gate.state.marking.val.length ∧
      pending.prepared.firing.state.candidate.val.length = source.gate.state.marking.val.length := by
  obtain ⟨run⟩ := PublicRelease.returned source budget pending back next actual
  obtain ⟨_, same, _⟩ := AuditedRelease.prepare_evidence _ _ _ _ _ _
    (by simpa only [PublicRelease.audit_shared] using run.audit_call)
  rw [same]
  exact preparation_width source aligned run.prepared run.prepareBack run.prepared_call

theorem committed_preserves (source target : Simulation) (aligned : Aligned source.gate)
    (budget next : PublicRelease.Budget)
    (decision : core.result.Result CommittedRelease.Receipt audit.AuditedReleaseError)
    (actual : audit.Simulation.release_audited source budget = ok (decision, target, next)) :
    Aligned target.gate := by
  obtain ⟨run⟩ := CommittedRelease.returned source target budget next decision actual
  cases run with
  | refused error back next prepared => exact prepared_refused source aligned budget next error back prepared
  | installed pending back next remaining prepared firing charged frame =>
    have widths := prepared_width source aligned budget next pending back prepared
    rw [frame]
    exact aligned.with_state _ widths.2 widths.1

end Navier.SourceProofs.ReleaseGate

/-- info: 'Navier.SourceProofs.ReleaseGate.selection_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.selection_preserves

/-- info: 'Navier.SourceProofs.ReleaseGate.preparation_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.preparation_cancelled

/-- info: 'Navier.SourceProofs.ReleaseGate.preparation_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.preparation_width

/-- info: 'Navier.SourceProofs.ReleaseGate.preparation_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.preparation_refused

/-- info: 'Navier.SourceProofs.ReleaseGate.prepared_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.prepared_refused

/-- info: 'Navier.SourceProofs.ReleaseGate.prepared_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.prepared_cancelled

/-- info: 'Navier.SourceProofs.ReleaseGate.prepared_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.prepared_width

/-- info: 'Navier.SourceProofs.ReleaseGate.committed_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseGate.committed_preserves
