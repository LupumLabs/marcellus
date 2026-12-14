import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFrames

/-! Scale carries the completed source snapshots into the global stage invariant.
Odd visits reuse factors only after identifying the unchanged catalogue mode. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariantScale

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger OwnerInvariantDefs

noncomputable section

theorem successful {receipt : Receipt} (setup : SetupWitness receipt) {count : Nat}
    (visits : Visits setup count) (entry : VisitWitness setup count) (before after : State)
    (invariant : Active visits entry before) (called : step receipt before = ok (.Ok (), after)) :
    CoreInv receipt after := by
  have advanced := ChargeTraversal.step_successful receipt before after invariant called
  rcases advanced.next with ⟨_, continuing⟩ | ⟨_, finished⟩
  · exact CoreInv.scale setup visits entry continuing
  · let next_visits := Visits.snoc visits entry
    by_cases final : count+1 = 6
    · have count_five : count = 5 := by omega
      subst count
      have stage : after.stage = .Combine := by
        simpa [ScaleAssembly.nextStage] using finished.stage
      exact CoreInv.combine setup next_visits finished.accumulator stage
    · have bound : count+1 < 6 := by have := entry.bound; omega
      have seeded : Seeded setup (count+1) next_visits after :=
        ⟨⟨bound, finished.visit, finished.accumulator⟩, finished.seed, finished.canonical_moments⟩
      by_cases even : (count+1) % 2 = 0
      · refine CoreInv.factors setup next_visits seeded ?_ finished.index even
        simpa only [ScaleAssembly.nextStage, if_neg final, if_pos even] using finished.stage
      · have factors : FactorAssembly.FactorsMeaning setup.inputs
            (ResidualPrefix.catalogueWord ⟨count+1, bound⟩) after.workspace.factors := by
          rw [OwnerInvariantFrames.catalogue_next_odd count bound even]
          have source := entry.factors
          rw [entry.inputs] at source
          have same : after.workspace.factors = entry.entry.workspace.factors := by
            rw [advanced.source.frame, invariant.snapshot]
          rw [same]
          exact source
        refine CoreInv.reconstruction setup next_visits ⟨seeded, factors, ?_⟩ ?_ ?_
        · rw [finished.index]
          exact ReconstructionPrefix.initial receipt setup.inputs _ after.workspace
        · simpa only [ScaleAssembly.nextStage, if_neg final, if_neg even] using finished.stage
        · rw [finished.index]
          decide

theorem combine_successful {receipt : Receipt} (setup : SetupWitness receipt) (visits : Visits setup 6)
    (before after : State) (accumulator : Accumulator visits before.workspace)
    (stage : before.stage = .Combine) (called : step receipt before = ok (.Ok (), after)) : CoreInv receipt after := by
  obtain ⟨_, complete⟩ := ChargeTraversal.combine_successful receipt visits before after accumulator stage called
  exact CoreInv.complete setup visits complete

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariantScale
