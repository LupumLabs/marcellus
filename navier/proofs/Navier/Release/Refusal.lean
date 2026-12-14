import Navier.Release.Committed

/-! Preparation and audit refusals preserve the live field without undoing scratch or audit work. -/

open Aeneas Aeneas.Std Result
open NavierReleaseCallerSource NavierReleaseCallerSource.hybrid

namespace Navier.SourceProofs.ReleaseRefusal

variable [NavierSource.PublicTypes] [Operations]

private theorem preparation_frame (source : Simulation) (error : HybridError)
    (back : PublicRelease.Preparation → Simulation)
    (actual : Simulation.prepare_release source = ok (.Err error, back)) :
    (back (.Err error)).state = source.state ∧ (back (.Err error)).model = source.model := by
  cases selected : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize with
  | fail error => simp only [Simulation.prepare_release, selected, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [Simulation.prepare_release, selected, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨outcome, gateBack⟩ := tuple
    cases outcome with
    | Err refused =>
      simp! only [Simulation.prepare_release, selected, bind_tc_ok, Result.ok.injEq,
        Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      exact ⟨rfl, rfl⟩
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
            simp only [frame, and_self]

theorem prepared_frame (source : Simulation) (budget next : PublicRelease.Budget)
    (error : audit.AuditedReleaseError) (back : PublicRelease.Audited → Simulation)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Err error, back, next)) :
    (back (.Err error)).state = source.state ∧ (back (.Err error)).model = source.model := by
  obtain ⟨run⟩ := PublicRelease.refusal_returned source budget error back next actual
  cases run with
  | preparation cause prepareBack prepared => exact preparation_frame source cause prepareBack prepared
  | audited prepared prepareBack error auditBack next prepared_call audit_call =>
    obtain ⟨_, ⟨_, frame⟩, _⟩ := PublicRelease.audit_refusal_returns_owner _ _ _ _ _ _ _ prepared_call audit_call
    exact ⟨by rw [frame], by rw [frame]⟩

theorem committed_frame (source target : Simulation) (budget next : PublicRelease.Budget)
    (error : audit.AuditedReleaseError)
    (actual : audit.Simulation.release_audited source budget = ok (.Err error, target, next)) :
    target.state = source.state ∧ target.model = source.model := by
  obtain ⟨run⟩ := CommittedRelease.returned source target budget next (.Err error) actual
  cases run with
  | refused error back next prepared => exact prepared_frame _ _ _ _ _ prepared

end Navier.SourceProofs.ReleaseRefusal

/-- info: 'Navier.SourceProofs.ReleaseRefusal.prepared_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseRefusal.prepared_frame

/-- info: 'Navier.SourceProofs.ReleaseRefusal.committed_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseRefusal.committed_frame
