import Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedgerPhase

/-! Local original physical integral bound from an ordered six-visit ledger.
Initialized owner history must derive this evidence; a supplied ledger is not
a completed-owner certificate. All eighteen native contributions are retained. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedger

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open Navier.FreeSurfaceResponse
open TraversalContext ChargeWitness ChargeLedger PhysicalChargeLedgerLookup PhysicalChargeLedgerPhase

def catalogueIntegral (receipt : Receipt) (parameters : Parameters) (duration : ℝ) : ℝ :=
  ∫ time in (0 : ℝ)..duration, ∑ mode : Fin 3,
    ‖ResidualMoments.path (fun power => ResidualCharge.physicalResidual parameters (responseBand.frequency mode)
      (PhysicalAssemblyFields.w receipt mode power) (PhysicalAssemblyFields.potential receipt mode power)
      (PhysicalAssemblyFields.rate receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power)
      (PhysicalAssemblyFields.heightRate receipt mode power) (PhysicalAssemblyFields.height receipt mode power)
      (PhysicalLoad.coefficient receipt mode power)) (time/duration)‖^2

def physicalIntegral {receipt : Receipt} (setup : SetupWitness receipt) : ℝ :=
  catalogueIntegral receipt (originalParameters setup) (originalDuration receipt)

theorem physicalIntegral_setup_independent {receipt : Receipt} (first second : SetupWitness receipt) :
    physicalIntegral first = physicalIntegral second := by rfl

def majorant {receipt : Receipt} (setup : SetupWitness receipt) (visits : Visits setup 6) : ℝ :=
  ∑ mode : Fin 3, ResidualCharge.charge (originalParameters setup) (responseBand.frequency mode) (originalDuration receipt)
    (PhysicalAssembly.poloidalCoefficients setup.inputs mode (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)))
    (PhysicalAssembly.transverseCoefficients setup.inputs (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)))
    (PhysicalAssembly.kinematicCoefficients setup.inputs (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)))

theorem mode_charge_eq {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) (mode : Fin 3) :
    ResidualCharge.charge (originalParameters setup) (responseBand.frequency mode) (originalDuration receipt)
      (PhysicalAssembly.poloidalCoefficients setup.inputs mode (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)))
      (PhysicalAssembly.transverseCoefficients setup.inputs (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)))
      (PhysicalAssembly.kinematicCoefficients setup.inputs (fun phase => current visits (PhysicalAssemblyFields.visit mode phase))) =
        (phaseContribution visits mode 0 : ℝ) + (phaseContribution visits mode 1 : ℝ) + (phaseContribution visits mode 2 : ℝ) := by
  have hp := poloidal_phase_charge visits mode
  have ht := transverse_phase_charge visits mode
  have hk := kinematic_phase_charge visits mode
  unfold ResidualCharge.charge
  linear_combination -hp -ht -hk

theorem ledger_quotient_eq_phase_sum {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) :
    (ChargeTraversal.ledgerTotal visits : ℚ)/(denote setup.denominator : ℚ) =
      ∑ mode : Fin 3, (phaseContribution visits mode 0 + phaseContribution visits mode 1 + phaseContribution visits mode 2) := by
  rw [ledgerTotal_eq_catalogue, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro mode _
  simp only [Int.cast_sum, Fin.sum_univ_three, Int.cast_add, Finset.sum_div,
    add_div, phaseContribution, Finset.sum_add_distrib]

theorem majorant_eq_ledger_quotient {receipt : Receipt} (setup : SetupWitness receipt) (visits : Visits setup 6) :
    majorant setup visits = (((ChargeTraversal.ledgerTotal visits : ℚ)/(denote setup.denominator : ℚ) : ℚ) : ℝ) := by
  rw [ledger_quotient_eq_phase_sum, Rat.cast_sum]
  unfold majorant
  apply Finset.sum_congr rfl
  intro mode _
  rw [mode_charge_eq, Rat.cast_add, Rat.cast_add]

theorem physical_integral_le_majorant {receipt : Receipt} (setup : SetupWitness receipt) (visits : Visits setup 6) :
    physicalIntegral setup ≤ majorant setup visits := by
  have bound := PhysicalAssembly.physical_catalogue_integral_bound (base visits) (current visits) (context visits) (columns visits)
  change catalogueIntegral receipt (PhysicalAssemblyFields.parameters receipt setup.inputs (context visits 0).setup)
    (PhysicalInputs.durationQ receipt : ℝ) ≤ _ at bound
  simp only [PhysicalAssemblyFields.parameters_original, PhysicalInputs.duration_cast] at bound
  simpa only [physicalIntegral, majorant, originalParameters, originalDuration] using bound

theorem physical_integral_le_ledger {receipt : Receipt} (setup : SetupWitness receipt) (visits : Visits setup 6) :
    physicalIntegral setup ≤ (((ChargeTraversal.ledgerTotal visits : ℚ)/(denote setup.denominator : ℚ) : ℚ) : ℝ) := by
  rw [← majorant_eq_ledger_quotient]
  exact physical_integral_le_majorant setup visits

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedger
