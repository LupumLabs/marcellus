import Navier.Release.SelectionProgress
import Navier.Release.AcquisitionProgress
import Navier.Release.Committed

/-! Native leaf returns suffice for the complete audited release caller. -/

open Aeneas Aeneas.Std Result
open NavierReleaseCallerSource NavierReleaseCallerSource.hybrid
open Navier.ReleasePreparation (Firing)

namespace Navier.SourceProofs.PublicRelease

theorem selection_total (source : Navier.ReleasePreparation.Gate)
    (aligned : Navier.ReleasePreparation.Aligned source) :
    ∃ decision back,
      NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source 0#usize = ok (decision, back) := by
  obtain ⟨decision, back, actual⟩ := Navier.ReleasePreparation.prepare_total source 0#usize aligned
  cases decision <;>
    simp! only [NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare, actual, bind_tc_ok] <;>
    exact ⟨_, _, rfl⟩

variable [NavierSource.PublicTypes] [Operations]

/-- Native effects are required only after successful selection of a present particle. -/
structure NativeReturns (source : Simulation) : Prop where
  deposit : ∀ firing back,
    NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize = ok (.Ok firing, back) →
    ∀ particle, source.state.particle = some particle →
      ∃ dissolved, release.deposit source.model (alloc.vec.Vec.deref source.state.dissolved) particle = ok dissolved
  check : ∀ firing back,
    NavierReleaseCallerSource.minerva.metis.petri.execution.PetriExecution.prepare source.gate 0#usize = ok (.Ok firing, back) →
    ∀ particle, source.state.particle = some particle →
    ∀ dissolved, release.deposit source.model (alloc.vec.Vec.deref source.state.dissolved) particle = ok dissolved →
      ∃ decision, Simulation.check_state source.model source.initial_inventory source.tolerance
        (Navier.ReleaseConstruction.candidate source.state dissolved) (.Release source.state.time) = ok decision

theorem prepare_total (source : Simulation) (aligned : Navier.ReleasePreparation.Aligned source.gate)
    (native : NativeReturns source) :
    ∃ decision back, Simulation.prepare_release source = ok (decision, back) := by
  obtain ⟨decision, gateBack, selected⟩ := selection_total source.gate aligned
  cases decision with
  | Err error =>
    simp! only [Simulation.prepare_release, selected, bind_tc_ok]
    exact ⟨_, _, rfl⟩
  | Ok firing =>
    cases present : source.state.particle with
    | none =>
      have built := Navier.ReleaseConstruction.no_particle depositCall checkCall firing source.state
        source.model (source.model, source.initial_inventory, source.tolerance) present
      simp! only [Simulation.prepare_release, selected, preparation_shared, built,
        HybridError.from_release, bind_tc_ok]
      exact ⟨_, _, rfl⟩
    | some particle =>
      obtain ⟨dissolved, deposited⟩ := native.deposit firing gateBack selected particle present
      obtain ⟨decision, checked⟩ := native.check firing gateBack selected particle present dissolved deposited
      cases decision with
      | Err error =>
        have built := Navier.ReleaseConstruction.check_refusal depositCall checkCall firing source.state
          source.model (source.model, source.initial_inventory, source.tolerance) particle present dissolved deposited error checked
        simp! only [Simulation.prepare_release, selected, preparation_shared, built,
          HybridError.from_release, bind_tc_ok]
        exact ⟨_, _, rfl⟩
      | Ok acceptance => exact ⟨_, _, prepare_success source firing gateBack particle dissolved acceptance selected present deposited checked⟩

theorem audited_total (source : Simulation) (budget : Budget)
    (aligned : Navier.ReleasePreparation.Aligned source.gate) (native : NativeReturns source) :
    ∃ decision back next, audit.Simulation.prepare_release_audited source budget = ok (decision, back, next) := by
  obtain ⟨decision, back, prepared⟩ := prepare_total source aligned native
  cases decision with
  | Err error => exact ⟨_, _, _, preparation_refused source budget error back prepared⟩
  | Ok pending =>
    obtain ⟨result, auditBack, next, audited⟩ := AuditedRelease.prepare_total pending source.model.length budget
    exact ⟨_, _, _, audit_called source budget next pending back result auditBack prepared (by simpa only [audit_shared] using audited)⟩

theorem release_total (source : Simulation) (budget : Budget)
    (aligned : Navier.ReleasePreparation.Aligned source.gate) (native : NativeReturns source) :
    ∃ result, audit.Simulation.release_audited source budget = ok result := by
  obtain ⟨decision, back, next, prepared⟩ := audited_total source budget aligned native
  cases decision with
  | Err error =>
    simp! only [audit.Simulation.release_audited, prepared, bind_tc_ok]
    exact ⟨_, rfl⟩
  | Ok pending =>
    obtain ⟨remaining, _, _, committed, _⟩ := commit_returns_owner source budget pending back next prepared
    simp! only [audit.Simulation.release_audited, prepared, CommittedRelease.commit_shared, committed, bind_tc_ok]
    exact ⟨_, rfl⟩

end Navier.SourceProofs.PublicRelease

/-- info: 'Navier.SourceProofs.PublicRelease.selection_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicRelease.selection_total

/-- info: 'Navier.SourceProofs.PublicRelease.prepare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicRelease.prepare_total

/-- info: 'Navier.SourceProofs.PublicRelease.audited_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicRelease.audited_total

/-- info: 'Navier.SourceProofs.PublicRelease.release_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PublicRelease.release_total
