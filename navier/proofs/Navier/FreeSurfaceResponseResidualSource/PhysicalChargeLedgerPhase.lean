import Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerLookup

/-! Actual visit snapshots supply every premise of channel and phase charge
normalization. The physical point and duration are the original receipt words. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerPhase

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open Navier.FreeSurfaceResponse
open TraversalContext ChargeWitness ChargeLedger PhysicalChargeLedgerLookup

def originalParameters {receipt : Receipt} (setup : SetupWitness receipt) : Parameters :=
  (PhysicalInputs.parameterWords receipt setup.inputs setup.context).parameters

def originalDuration (receipt : Receipt) : ℝ := wordValue receipt.duration.bits.val

theorem parameters_provenance {receipt : Receipt} (setup : SetupWitness receipt) :
    PhysicalAssemblyFields.parameters receipt setup.inputs setup.context = originalParameters setup :=
  PhysicalAssemblyFields.parameters_original _ _ _

theorem duration_provenance {receipt : Receipt} (setup : SetupWitness receipt) :
    (ChargeNormalization.duration setup.inputs : ℝ) = originalDuration receipt :=
  PhysicalAssemblyFields.duration_cast setup.context

theorem duration_positive {receipt : Receipt} (setup : SetupWitness receipt) : 0 < originalDuration receipt := by
  rw [originalDuration, ← PhysicalInputs.duration_cast]
  exact_mod_cast PhysicalInputs.duration_positive setup.context

theorem denominator_positive {receipt : Receipt} (setup : SetupWitness receipt) :
    (0 : ℚ) < (denote setup.denominator : ℚ) :=
  FactorNormalization.actual_denominator_positive setup.inputs setup.denominator setup.denominator_call
    (PhysicalAssemblyInputs.nonzero setup.context)

def base {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) : Workspace :=
  (lookup visits index).base

def current {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) : Workspace :=
  (lookup visits index).entry.workspace

theorem context {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) :
    ResidualPrefix.Context receipt setup.inputs index (base visits index) :=
  (lookup visits index).context

theorem columns {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) (kind : Fin 3) :
    ResidualPrefix.Completed receipt setup.inputs index (base visits index) (current visits index) kind :=
  (lookup visits index).columns kind

theorem inputs {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) :
    (current visits index).inputs = setup.inputs := (lookup visits index).inputs

theorem denominator {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) :
    (current visits index).denominator = setup.denominator := (lookup visits index).denominator

theorem factors {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) :
    FactorAssembly.FactorsMeaning (current visits index).inputs (ResidualPrefix.catalogueWord index) (current visits index).factors :=
  (lookup visits index).factors

theorem exact_moments {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (index : Fin 6) :
    ChargeNormalization.MomentsExact (current visits index) := (lookup visits index).exact_moments

theorem visit_channel_charge {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6)
    (index : Fin 6) (channel : Fin 3) :
    (contribution (lookup visits index) channel : ℚ)/(denote setup.denominator : ℚ) =
      ChargeNormalization.duration setup.inputs *
        ChargeNormalization.channelWeight setup.inputs (ResidualPrefix.catalogueWord index) (channelWord channel) *
        ResidualMoments.tensorGram (fun time power =>
          (MomentGram.storedCoefficients (current visits index) (channelWord channel) time power : ℚ)/
            ChargeNormalization.channelDivisor setup.inputs (ResidualPrefix.catalogueWord index) (channelWord channel)) := by
  have correct := ChargeNormalization.completed_channel_charge (current visits index) (exact_moments visits index)
    (ResidualPrefix.catalogueWord index) (channelWord channel) channel.isLt (factors visits index)
    (lookup visits index).denominator_call
    (by simpa only [inputs visits index] using PhysicalAssemblyInputs.nonzero setup.context)
  simpa only [← contribution_cast, current, (lookup visits index).inputs, (lookup visits index).denominator] using correct

def phaseContribution {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6)
    (mode : Fin 3) (channel : Fin 3) : ℚ :=
  ∑ phase : Fin 2, (contribution (lookup visits (PhysicalAssemblyFields.visit mode phase)) channel : ℚ)/
    (denote setup.denominator : ℚ)

theorem phaseContribution_components {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6)
    (mode : Fin 3) (channel : Fin 3) :
    phaseContribution visits mode channel = ∑ phase : Fin 2,
      ChargeNormalization.componentNumerator (current visits (PhysicalAssemblyFields.visit mode phase)) (channelWord channel) channel.isLt /
        (denote (current visits (PhysicalAssemblyFields.visit mode phase)).denominator : ℚ) := by
  apply Finset.sum_congr rfl
  intro phase _
  rw [contribution_cast, denominator]
  rfl

private theorem phase_factors {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6)
    (mode : Fin 3) (phase : Fin 2) :
    FactorAssembly.FactorsMeaning setup.inputs (PhysicalAssembly.catalogue mode)
      (current visits (PhysicalAssemblyFields.visit mode phase)).factors := by
  simpa only [inputs, PhysicalAssembly.catalogue_visit] using factors visits (PhysicalAssemblyFields.visit mode phase)

private theorem phase_denominator {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6)
    (mode : Fin 3) (phase : Fin 2) :
    assembly.denominator setup.inputs = ok (.Ok (current visits (PhysicalAssemblyFields.visit mode phase)).denominator) := by
  rw [denominator]
  exact setup.denominator_call

set_option backward.isDefEq.respectTransparency false in
theorem poloidal_phase_charge {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (mode : Fin 3) :
    (phaseContribution visits mode 0 : ℝ) =
      originalDuration receipt * ResidualDualBound.poloidalFactor (originalParameters setup) (responseBand.frequency mode) *
        ResidualMoments.gram (PhysicalAssembly.poloidalCoefficients setup.inputs mode
          (fun phase => current visits (PhysicalAssemblyFields.visit mode phase))) := by
  have correct := ChargeNormalization.phase_charge setup.inputs (PhysicalAssembly.catalogue mode)
    (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)) (fun phase => inputs visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => exact_moments visits (PhysicalAssemblyFields.visit mode phase)) (phase_factors visits mode) (phase_denominator visits mode)
    (PhysicalAssemblyInputs.nonzero setup.context) 0#usize (by decide)
  have weight := PhysicalAssemblyFields.poloidal_weight setup.context (PhysicalAssemblyFields.visit mode 0)
  simp only [PhysicalAssembly.catalogue_visit, PhysicalAssemblyFields.mode_visit, parameters_provenance] at weight
  rw [phaseContribution_components]
  simp only [show channelWord (0 : Fin 3) = 0#usize from rfl, ChargeNormalization.channelWeight,
    ChargeNormalization.channelDivisor, ↓reduceIte, Rat.cast_mul, duration_provenance setup, weight,
    PhysicalAssembly.poloidalCoefficients] at correct ⊢
  convert correct using 1
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem transverse_phase_charge {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (mode : Fin 3) :
    (phaseContribution visits mode 1 : ℝ) =
      originalDuration receipt * ResidualDualBound.transverseFactor (originalParameters setup) (responseBand.frequency mode) *
        ResidualMoments.gram (PhysicalAssembly.transverseCoefficients setup.inputs
          (fun phase => current visits (PhysicalAssemblyFields.visit mode phase))) := by
  have correct := ChargeNormalization.phase_charge setup.inputs (PhysicalAssembly.catalogue mode)
    (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)) (fun phase => inputs visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => exact_moments visits (PhysicalAssemblyFields.visit mode phase)) (phase_factors visits mode) (phase_denominator visits mode)
    (PhysicalAssemblyInputs.nonzero setup.context) 1#usize (by decide)
  have weight := PhysicalAssemblyFields.transverse_weight setup.context (PhysicalAssemblyFields.visit mode 0)
  simp only [PhysicalAssembly.catalogue_visit, PhysicalAssemblyFields.mode_visit, parameters_provenance] at weight
  rw [phaseContribution_components]
  simp only [show channelWord (1 : Fin 3) = 1#usize from rfl, ChargeNormalization.channelWeight,
    ChargeNormalization.channelDivisor, show (1#usize : Usize) ≠ 0#usize by decide, ↓reduceIte,
    Rat.cast_mul, duration_provenance setup, weight, PhysicalAssembly.transverseCoefficients] at correct ⊢
  convert correct using 1
  rfl

theorem kinematic_phase_charge {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (mode : Fin 3) :
    (phaseContribution visits mode 2 : ℝ) =
      originalDuration receipt * (originalParameters setup).restoring (responseBand.frequency mode) *
        ResidualMoments.gram (PhysicalAssembly.kinematicCoefficients setup.inputs
          (fun phase => current visits (PhysicalAssemblyFields.visit mode phase))) := by
  have correct := ChargeNormalization.phase_kinematic_charge setup.inputs (PhysicalAssembly.catalogue mode)
    (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)) (fun phase => inputs visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => exact_moments visits (PhysicalAssemblyFields.visit mode phase)) (phase_factors visits mode) (phase_denominator visits mode)
    (PhysicalAssemblyInputs.nonzero setup.context)
  have weight := PhysicalAssemblyFields.kinematic_weight setup.context (PhysicalAssemblyFields.visit mode 0)
  simp only [PhysicalAssembly.catalogue_visit, PhysicalAssemblyFields.mode_visit, parameters_provenance] at weight
  rw [phaseContribution_components]
  simpa only [show channelWord (2 : Fin 3) = 2#usize from rfl, Rat.cast_mul, duration_provenance setup, weight,
    PhysicalAssembly.kinematicCoefficients] using correct

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerPhase
