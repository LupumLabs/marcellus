import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFrames

/-! Actual Reconstruction and residual writes advance their current prefixes
while retaining the initialized owner's ledger, scalar context and moment seed. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariantWorkspace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger OwnerInvariantDefs

noncomputable section

theorem reconstruction_successful {receipt : Receipt} (setup : SetupWitness receipt) {count : Nat}
    (visits : Visits setup count) (before after : State) (invariant : Reconstruction setup count visits before)
    (stage : before.stage = .Reconstruction) (inside : before.index.val < 60)
    (called : step receipt before = ok (.Ok (), after)) : CoreInv receipt after := by
  have bound : before.mode_phase.val < 6 := by rw [invariant.seeded.core.visit]; exact invariant.seeded.core.bound
  have context : TraversalContext.SetupContext receipt before.workspace.inputs := by
    rw [invariant.seeded.core.accumulator.inputs]
    exact setup.context
  have current_prefix : ReconstructionPrefix.Prefix receipt before.workspace.inputs ⟨before.mode_phase.val, bound⟩
      before.workspace before.index.val := by
    simpa only [invariant.seeded.core.accumulator.inputs, invariant.seeded.core.visit] using invariant.written
  obtain ⟨advanced, written⟩ := ReconstructionTraversal.step_successful receipt before after context bound stage inside current_prefix called
  have frame := OwnerInvariantFrames.reconstruction advanced
  have seeded := frame.seeded invariant.seeded
  have factors : FactorAssembly.FactorsMeaning setup.inputs
      (ResidualPrefix.catalogueWord ⟨count, seeded.core.bound⟩) after.workspace.factors := by
    have same := congrArg (fun state : State => state.workspace.factors) advanced.frame
    rw [same]
    exact invariant.factors
  have written_setup : ReconstructionPrefix.Prefix receipt setup.inputs ⟨count, seeded.core.bound⟩
      after.workspace (before.index.val+1) := by
    simpa only [invariant.seeded.core.accumulator.inputs, invariant.seeded.core.visit] using written
  by_cases last : before.index.val+1 = 60
  · have index : after.index.val = 0 := by simpa only [if_pos last] using advanced.index
    have complete : ReconstructionPrefix.Completed receipt setup.inputs ⟨count, seeded.core.bound⟩ after.workspace := by
      simpa only [last] using written_setup
    have base_context : ResidualPrefix.Context receipt setup.inputs ⟨count, seeded.core.bound⟩ after.workspace :=
      ⟨setup.context, seeded.core.accumulator.inputs, complete, factors⟩
    refine CoreInv.residual setup visits after.workspace 0
      ⟨⟨seeded.core, base_context, ResidualPrefix.SameData.refl _⟩, seeded.seed, seeded.canonical, ?_, ?_⟩ ?_ ?_
    · rw [index]
      exact ResidualPrefix.initial receipt setup.inputs _ _ _ 0
    · intro other impossible
      change other.val < 0 at impossible
      omega
    · simpa [ResidualPrefix.stage, last] using advanced.stage
    · change after.index.val < 36
      omega
  · have index : after.index.val = before.index.val+1 := by simpa only [if_neg last] using advanced.index
    refine CoreInv.reconstruction setup visits ⟨seeded, factors, ?_⟩ ?_ ?_
    · rw [index]
      exact written_setup
    · simpa only [if_neg last] using advanced.stage
    · omega

theorem residual_call {receipt : Receipt} (setup : SetupWitness receipt) {count : Nat}
    (visits : Visits setup count) (base : Workspace) (kind : Fin 3) (before after : State)
    (invariant : Residual setup count visits base kind before)
    (stage : before.stage = ResidualPrefix.stage kind) (inside : before.index.val < ResidualPrefix.count kind)
    (called : step receipt before = ok (.Ok (), after)) :
    ResidualTraversal.Advanced receipt setup.inputs ⟨count, invariant.based.core.bound⟩ base kind before inside after ∧
      ResidualPrefix.Prefix receipt setup.inputs ⟨count, invariant.based.core.bound⟩ base after.workspace kind (before.index.val+1) := by
  fin_cases kind
  · exact ResidualTraversal.poloidal_successful receipt setup.inputs _ base before after
      invariant.based.context invariant.based.same invariant.based.core.visit stage inside invariant.written called
  · exact ResidualTraversal.transverse_successful receipt setup.inputs _ base before after
      invariant.based.context invariant.based.same invariant.based.core.visit stage inside invariant.written called
  · exact ResidualTraversal.kinematic_successful receipt setup.inputs _ base before after
      invariant.based.context invariant.based.same stage inside invariant.written called

theorem residual_successful {receipt : Receipt} (setup : SetupWitness receipt) {count : Nat}
    (visits : Visits setup count) (base : Workspace) (kind : Fin 3) (before after : State)
    (invariant : Residual setup count visits base kind before)
    (stage : before.stage = ResidualPrefix.stage kind) (inside : before.index.val < ResidualPrefix.count kind)
    (called : step receipt before = ok (.Ok (), after)) : CoreInv receipt after := by
  obtain ⟨advanced, written⟩ := residual_call setup visits base kind before after invariant stage inside called
  have frame := OwnerInvariantFrames.residual advanced
  have core := frame.charge.core invariant.based.core
  have based : Based setup count visits base after :=
    ⟨core, invariant.based.context, advanced.sameData invariant.based.same⟩
  have seed := frame.seed invariant.seed
  have canonical := MomentCanonical.same_moments frame.moments invariant.canonical
  by_cases last : before.index.val+1 = ResidualPrefix.count kind
  · have index : after.index.val = 0 := by simpa only [if_pos last] using advanced.index
    have completed : ResidualPrefix.Completed receipt setup.inputs ⟨count, core.bound⟩ base after.workspace kind := by
      simpa only [last] using written
    have all_previous : ∀ other : Fin 3, other.val ≤ kind.val →
        ResidualPrefix.Completed receipt setup.inputs ⟨count, core.bound⟩ base after.workspace other := by
      intro other earlier
      by_cases same : other.val = kind.val
      · have equal : other = kind := Fin.ext same
        subst other
        exact completed
      · exact advanced.preservesOther (invariant.earlier other (by omega)) (by omega)
    by_cases final_kind : kind.val = 2
    · have equal : kind = 2 := Fin.ext final_kind
      subst kind
      have moments : after.stage = .Moments := by
        simpa [last, ResidualPrefix.nextStage] using advanced.stage
      refine CoreInv.moments setup visits base ⟨based, ?_, ?_⟩
      · intro other
        exact all_previous other (by have := other.isLt; omega)
      · exact ⟨MomentTraversal.initial_moments after moments seed.channel seed.first seed.second seed.zero, canonical⟩
    · let next : Fin 3 := ⟨kind.val+1, by have := kind.isLt; omega⟩
      have next_stage : ResidualPrefix.nextStage kind = ResidualPrefix.stage next := by
        fin_cases kind
        · rfl
        · rfl
        · exact False.elim (final_kind rfl)
      refine CoreInv.residual setup visits base next ⟨based, seed, canonical, ?_, ?_⟩ ?_ ?_
      · rw [index]
        exact ResidualPrefix.initial receipt setup.inputs _ base after.workspace next
      · intro other earlier
        exact all_previous other (by change other.val < kind.val+1 at earlier; omega)
      · simpa only [if_pos last, next_stage] using advanced.stage
      · have positive := (ResidualPrefix.count_bounds next).1
        omega
  · have index : after.index.val = before.index.val+1 := by simpa only [if_neg last] using advanced.index
    refine CoreInv.residual setup visits base kind ⟨based, seed, canonical, ?_, ?_⟩ ?_ ?_
    · rw [index]
      exact written
    · intro other earlier
      exact advanced.preservesOther (invariant.earlier other earlier) (by omega)
    · simpa only [if_neg last] using advanced.stage
    · omega

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariantWorkspace
