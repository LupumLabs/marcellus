import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantDefs
import Navier.FreeSurfaceResponseResidualSource.ReconstructionTraversal

/-! Narrow frame transports for the concrete live invariant. Their equalities
are discharged by each accepted source transition's full-state frame. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFrames

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger OwnerInvariantDefs

noncomputable section

structure ChargeFrame (before after : State) : Prop where
  inputs : after.workspace.inputs = before.workspace.inputs
  denominator : after.workspace.denominator = before.workspace.denominator
  charges : after.workspace.charges = before.workspace.charges
  visit : after.mode_phase = before.mode_phase

structure SeedFrame (before after : State) : Prop where
  charge : ChargeFrame before after
  moments : after.workspace.moments = before.workspace.moments
  channel : after.channel = before.channel
  first : after.first = before.first
  second : after.second = before.second

theorem ChargeFrame.core {receipt : Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {before after : State} (frame : ChargeFrame before after)
    (prior : VisitCore setup count visits before) : VisitCore setup count visits after := by
  refine ⟨prior.bound, ?_, prior.accumulator.transport frame.inputs frame.denominator frame.charges⟩
  exact (congrArg UScalar.val frame.visit).trans prior.visit

theorem SeedFrame.seed {before after : State} (frame : SeedFrame before after)
    (prior : ResidualTraversal.MomentSeed before) : ResidualTraversal.MomentSeed after := by
  refine ⟨frame.channel.trans prior.channel, frame.first.trans prior.first, frame.second.trans prior.second, ?_⟩
  intro channel bound
  rw [frame.moments]
  exact prior.zero channel bound

theorem SeedFrame.seeded {receipt : Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {before after : State} (frame : SeedFrame before after)
    (prior : Seeded setup count visits before) : Seeded setup count visits after :=
  ⟨frame.charge.core prior.core, frame.seed prior.seed,
    MomentCanonical.same_moments frame.moments prior.canonical⟩

theorem clocks {receipt : Receipt} {before after : State}
    (advanced : PreparationStages.Clocks.Advanced receipt before after) : SeedFrame before after := by
  rw [advanced.frame]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem factors {before after : State} (advanced : PreparationStages.ModeFactors.Advanced before after) :
    SeedFrame before after := by
  rw [advanced.frame]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem reconstruction {receipt : Receipt} {before after : State} {inside : before.index.val < 60}
    (advanced : ReconstructionTraversal.Advanced receipt before inside after) : SeedFrame before after := by
  rw [advanced.frame]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem residual {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    {kind : Fin 3} {before after : State} {inside : before.index.val < ResidualPrefix.count kind}
    (advanced : ResidualTraversal.Advanced receipt inputs visit base kind before inside after) :
    SeedFrame before after := by
  rw [advanced.frame]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem moments {before after : State} {valid : MomentTraversal.CursorValid before}
    (advanced : MomentCanonical.Advanced before valid after) : ChargeFrame before after := by
  rw [advanced.traversal.frame]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem moments_sameData {before after : State} {valid : MomentTraversal.CursorValid before}
    (advanced : MomentCanonical.Advanced before valid after) (base : Workspace)
    (prior : ResidualPrefix.SameData base before.workspace) : ResidualPrefix.SameData base after.workspace := by
  rw [advanced.traversal.frame]
  exact ⟨prior.inputs, prior.factors, prior.w, prior.chi, prior.eta⟩

theorem moments_columns {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    {before after : State} {valid : MomentTraversal.CursorValid before}
    (advanced : MomentCanonical.Advanced before valid after) (kind : Fin 3)
    (prior : ResidualPrefix.Completed receipt inputs visit base before.workspace kind) :
    ResidualPrefix.Completed receipt inputs visit base after.workspace kind := by
  refine ⟨prior.bound, ?_⟩
  intro index inside
  have same : ResidualPrefix.stored after.workspace kind index = ResidualPrefix.stored before.workspace kind index := by
    rw [advanced.traversal.frame]
    unfold ResidualPrefix.stored
    split_ifs <;> rfl
  rw [same]
  exact prior.values index inside

theorem catalogue_value (visit : Fin 6) : (ResidualPrefix.catalogueWord visit).val =
    PreparationStages.ModeFactors.catalogueNumber (visit.val / 2) := by
  unfold ResidualPrefix.catalogueWord ReconstructionPrefix.mode PreparationStages.ModeFactors.catalogueNumber
  split_ifs <;> rfl

theorem catalogue_next_odd (count : Nat) (bound : count+1 < 6) (odd : (count+1) % 2 ≠ 0) :
    ResidualPrefix.catalogueWord ⟨count+1, bound⟩ = ResidualPrefix.catalogueWord ⟨count, by omega⟩ := by
  have quotient : (count+1)/2 = count/2 := by omega
  unfold ResidualPrefix.catalogueWord ReconstructionPrefix.mode
  simp only [quotient]

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFrames
