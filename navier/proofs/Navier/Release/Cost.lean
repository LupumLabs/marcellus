import Navier.Release.Refusal

/-! Refused release work preserves firing allowance, while retaining scratch and audit charges. -/

open Aeneas Aeneas.Std Result
open NavierReleaseCallerSource NavierReleaseCallerSource.hybrid

namespace Navier.SourceProofs.ReleaseCost

variable [NavierSource.PublicTypes] [Operations]

omit [NavierSource.PublicTypes] [Operations] in
theorem selection_refused (source : Navier.ReleasePreparation.Gate)
    (error : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriSelectionError)
    (back : PublicRelease.Restore)
    (actual : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source 0#usize =
      ok (.Err error, back)) :
    ∃ scratch, ∀ result, back result = { source with state := { source.state with candidate := scratch } } := by
  unfold NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare at actual
  cases called : _root_.minerva.metis.petri.execution.PetriExecution.prepare source 0#usize with
  | fail error => simp only [called, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [called, bind_tc_div, reduceCtorEq] at actual
  | ok pair =>
    obtain ⟨result, nativeBack⟩ := pair
    cases result with
    | Ok firing => simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at actual
    | Err refused =>
      simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨rfl, backward⟩ := actual
      obtain ⟨scratch, frame⟩ := Navier.ReleasePreparation.refusal_restores_committed_state _ _ _ _ called
      exact ⟨scratch, fun result => by rw [← backward]; exact frame _⟩

theorem preparation_owner (source : Simulation) (error : HybridError)
    (back : PublicRelease.Preparation → Simulation)
    (actual : Simulation.prepare_release source = ok (.Err error, back)) :
    ∃ scratch, back (.Err error) =
      { source with gate := { source.gate with state := { source.gate.state with candidate := scratch } } } := by
  cases selected : NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize with
  | fail error => simp only [Simulation.prepare_release, selected, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [Simulation.prepare_release, selected, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨outcome, gateBack⟩ := tuple
    cases outcome with
    | Err refused =>
      obtain ⟨scratch, frame⟩ := selection_refused source.gate refused gateBack selected
      simp! only [Simulation.prepare_release, selected, bind_tc_ok, Result.ok.injEq,
        Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      exact ⟨scratch, by rw [frame]⟩
    | Ok firing =>
      obtain ⟨gate_frame, _, _, restored⟩ := PublicRelease.selection_ready _ _ _ selected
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
            refine ⟨firing.state.candidate, ?_⟩
            simp only [frame, restored]
            exact congrArg (fun state => { source with gate := { source.gate with state } }) gate_frame

def Refused (source target : Simulation) (budget next : PublicRelease.Budget) : Prop :=
  target.budget = source.budget ∧ target.gate.state.remaining = source.gate.state.remaining ∧
    next.remaining.val ≤ budget.remaining.val ∧ budget.remaining.val ≤ next.remaining.val + 1

theorem prepared_refusal (source : Simulation) (budget next : PublicRelease.Budget)
    (error : audit.AuditedReleaseError) (back : PublicRelease.Audited → Simulation)
    (actual : audit.Simulation.prepare_release_audited source budget = ok (.Err error, back, next)) :
    Refused source (back (.Err error)) budget next := by
  obtain ⟨run⟩ := PublicRelease.refusal_returned _ _ _ _ _ actual
  cases run with
  | preparation cause prepareBack prepared =>
    obtain ⟨scratch, frame⟩ := preparation_owner _ _ _ prepared
    simp only [Refused, frame]
    exact ⟨trivial, trivial, by omega, by omega⟩
  | audited prepared prepareBack error auditBack next prepared_call audit_call =>
    obtain ⟨_, ⟨_, frame⟩, debit⟩ := PublicRelease.audit_refusal_returns_owner _ _ _ _ _ _ _ prepared_call audit_call
    simp only [Refused, frame]
    refine ⟨trivial, trivial, ?_⟩
    rcases debit with ⟨_, rfl, _⟩ | charged <;> omega

theorem committed_refusal (source target : Simulation) (budget next : PublicRelease.Budget)
    (error : audit.AuditedReleaseError)
    (actual : audit.Simulation.release_audited source budget = ok (.Err error, target, next)) :
    Refused source target budget next := by
  obtain ⟨run⟩ := CommittedRelease.returned source target budget next (.Err error) actual
  cases run with
  | refused error back next prepared => exact prepared_refusal _ _ _ _ _ prepared

end Navier.SourceProofs.ReleaseCost

/-- info: 'Navier.SourceProofs.ReleaseCost.selection_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseCost.selection_refused

/-- info: 'Navier.SourceProofs.ReleaseCost.preparation_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseCost.preparation_owner

/-- info: 'Navier.SourceProofs.ReleaseCost.prepared_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseCost.prepared_refusal

/-- info: 'Navier.SourceProofs.ReleaseCost.committed_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseCost.committed_refusal
