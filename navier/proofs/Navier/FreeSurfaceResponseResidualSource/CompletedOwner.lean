import Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedger
import Navier.FreeSurfaceResponseResidualSource.OwnerHistory

/-! Successful actual finish after initialized public owner history bounds the
original physical catalogue integral by the returned exact total readout.
Setup and all six visits are derived internally, never supplied as authority. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseResidualSource.CompletedOwner

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual TraversalContext ChargeWitness

theorem finish_physical_bound (receipt : Receipt) (owner : ResidualAssessment) (charge : SquaredResidualCharge)
    (history : OwnerHistory.History receipt owner)
    (called : ResidualAssessment.finish owner = ok (.Complete charge)) :
    ∃ setup : SetupWitness receipt,
      charge.receipt = receipt ∧ charge.denominator = setup.denominator ∧ 0 < denote charge.denominator ∧
        PhysicalChargeLedger.physicalIntegral setup ≤ (Readouts.totalQ charge : ℝ) := by
  obtain ⟨setup, visits, finished⟩ := OwnerHistory.finish_successful receipt owner charge history called
  refine ⟨setup, finished.receipt, finished.denominator, finished.positive, ?_⟩
  rw [finished.total_ratio]
  exact PhysicalChargeLedger.physical_integral_le_ledger setup visits

theorem finish_original_integral_bound (receipt : Receipt) (owner : ResidualAssessment) (charge : SquaredResidualCharge)
    (history : OwnerHistory.History receipt owner)
    (called : ResidualAssessment.finish owner = ok (.Complete charge)) :
    charge.receipt = receipt ∧ 0 < denote charge.denominator ∧
      ∀ setup : SetupWitness receipt, PhysicalChargeLedger.physicalIntegral setup ≤ (Readouts.totalQ charge : ℝ) := by
  obtain ⟨derived, same, _, positive, bound⟩ := finish_physical_bound receipt owner charge history called
  refine ⟨same, positive, ?_⟩
  intro setup
  rw [PhysicalChargeLedger.physicalIntegral_setup_independent setup derived]
  exact bound

end
end Navier.FreeSurfaceResponseResidualSource.CompletedOwner
