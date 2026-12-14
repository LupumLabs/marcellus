import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFrames
import Navier.FreeSurfaceResponseResidualSource.OwnerPrelude
import Navier.FreeSurfaceResponseResidualSource.OwnerStepFacts

/-! Admission history and actual Setup construct the scalar context. Clock and
factor preparation retain the zero-visit ledger and the canonical moment seed. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariantPrepare

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger OwnerInvariantDefs

noncomputable section

theorem admission_successful (receipt : Receipt) (count : Nat) (before after : State)
    (history : AdmissionPrefix.History receipt count before) (called : step receipt before = ok (.Ok (), after)) :
    CoreInv receipt after := by
  have admitted := AdmissionPrefix.history_prefix receipt count before history
  by_cases more : count < 352
  · exact CoreInv.admission (AdmissionPrefix.History.advance history more called)
  · have final : count = 352 := by have := admitted.count_bound; omega
    subst count
    let setup := SetupWitness.capture receipt before after history called
    obtain ⟨advanced, charges, moments, _, _, visit, index, channel, first, second, _⟩ :=
      OwnerPrelude.admitted_setup receipt before after history called
    have accumulator : Accumulator (Visits.nil (setup := setup)) after.workspace :=
      Accumulator.initial setup after.workspace rfl rfl charges
    have seed : ResidualTraversal.MomentSeed after := by
      refine ⟨channel, first, second, ?_⟩
      intro current bound
      change SignedArithmetic.denote (ScaleAssembly.arrayAt after.workspace.moments ⟨current.val, bound⟩) = 0
      rw [moments]
      change SignedArithmetic.denote (ScaleAssembly.arrayAt ScaleAssembly.zeroMoments ⟨current.val, bound⟩) = 0
      rw [ScaleAssembly.zero_moment]
      exact SignedArithmetic.zero_value 128#usize
    have canonical : ScaleAssembly.MomentsCanonical after.workspace :=
      MomentCanonical.same_moments (before := Initialization.zeroWorkspace) moments MomentCanonical.zeroWorkspace_canonical
    refine CoreInv.clocks setup advanced.stage ?_ ?_ accumulator seed canonical
    · rw [index]
      decide
    · rw [visit]
      rfl

theorem clocks_successful {receipt : Receipt} (setup : SetupWitness receipt) (before after : State)
    (stage : before.stage = .Clocks) (inside : before.index.val < 2) (visit : before.mode_phase.val = 0)
    (accumulator : Accumulator (Visits.nil (setup := setup)) before.workspace)
    (seed : ResidualTraversal.MomentSeed before) (canonical : ScaleAssembly.MomentsCanonical before.workspace)
    (called : step receipt before = ok (.Ok (), after)) : CoreInv receipt after := by
  have counter := (OwnerStepFacts.clocks_counted receipt before after stage called).safe
  have advanced := PreparationStages.Clocks.step_successful receipt before after stage inside counter.1 called
  have frame := OwnerInvariantFrames.clocks advanced
  have next_accumulator := accumulator.transport frame.charge.inputs frame.charge.denominator frame.charge.charges
  have next_seed := frame.seed seed
  have next_canonical := MomentCanonical.same_moments frame.moments canonical
  have next_visit : after.mode_phase.val = 0 := (congrArg UScalar.val frame.charge.visit).trans visit
  by_cases last : before.index.val+1 = 2
  · refine CoreInv.factors setup Visits.nil ⟨⟨by decide, next_visit, next_accumulator⟩, next_seed, next_canonical⟩ ?_ ?_ rfl
    · simpa only [if_pos last] using advanced.stage
    · simpa only [if_pos last] using advanced.index
  · refine CoreInv.clocks setup ?_ ?_ next_visit next_accumulator next_seed next_canonical
    · simpa only [if_neg last] using advanced.stage
    · have index := advanced.index
      rw [if_neg last] at index
      omega

theorem factors_successful {receipt : Receipt} (setup : SetupWitness receipt) {count : Nat}
    (visits : Visits setup count) (before after : State) (invariant : Seeded setup count visits before)
    (stage : before.stage = .ModeFactors) (index : before.index.val = 0) (even : count % 2 = 0)
    (called : step receipt before = ok (.Ok (), after)) : CoreInv receipt after := by
  have valid : PreparationStages.ModeFactors.CursorValid before :=
    ⟨UScalar.eq_of_val_eq index, by rw [invariant.core.visit]; exact invariant.core.bound,
      by rw [invariant.core.visit]; exact even⟩
  have counter := (OwnerStepFacts.factors_counted receipt before after stage called).safe
  have advanced := PreparationStages.ModeFactors.step_successful receipt before after valid stage counter.1 called
  have seeded := (OwnerInvariantFrames.factors advanced).seeded invariant
  obtain ⟨mode, m, _, mode_value, _, m_value, _, _, factor_value⟩ := advanced.factors
  have catalogue : m = ResidualPrefix.catalogueWord ⟨count, seeded.core.bound⟩ := by
    apply UScalar.eq_of_val_eq
    rw [OwnerInvariantFrames.catalogue_value, m_value, mode_value, invariant.core.visit]
  have factors : FactorAssembly.FactorsMeaning setup.inputs
      (ResidualPrefix.catalogueWord ⟨count, seeded.core.bound⟩) after.workspace.factors := by
    simpa only [invariant.core.accumulator.inputs, catalogue] using factor_value
  refine CoreInv.reconstruction setup visits ⟨seeded, factors, ?_⟩ advanced.stage ?_
  · rw [advanced.index]
    exact ReconstructionPrefix.initial receipt setup.inputs _ after.workspace
  · rw [advanced.index]
    decide

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariantPrepare
