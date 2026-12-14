import Navier.FreeSurfaceResponseEvolutionSource.Meaning
import Navier.FreeSurfaceResponseResidualSource.OwnerHistory

/-! The initialized public history and actual finish derive Setup internally.
The later energy constructor adds no supplied allowance/fit/result meaning. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseEvolutionSource.CompletedSource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response free_surface.response.residual
open Navier.FreeSurfaceResponseResidualSource
open TraversalContext ChargeWitness ChargeLedger

/-- Local source endpoint for the analytic composition. No trajectory claim is
part of this theorem; the original receipt and its derived Setup are retained. -/
theorem finish_constructor_successful (receipt : TraversalContext.Receipt) (owner : ResidualAssessment)
    (charge : residual.SquaredResidualCharge) (history : OwnerHistory.History receipt owner)
    (finished : ResidualAssessment.finish owner = ok (.Complete charge))
    (budget after : Budget) (bound : evolution.EvolutionEnergyBound)
    (constructed : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (.Ok bound,after)) :
    ∃ setup : SetupWitness receipt, ∃ visits : Visits setup 6,
      OwnerHistory.Finished setup visits owner charge ∧ Meaning.Contract charge bound ∧
      (Meaning.allowanceQ bound : ℝ) =
        4*((Readouts.componentQ charge 0 : ℝ)+(Readouts.componentQ charge 1 : ℝ)) +
        8*PhysicalChargeLedgerPhase.originalDuration receipt*(Readouts.componentQ charge 2 : ℝ) := by
  obtain ⟨setup,visits,complete⟩ := OwnerHistory.finish_successful receipt owner charge history finished
  have meaning := Meaning.successful charge budget after bound constructed
  refine ⟨setup,visits,complete,meaning,?_⟩
  simpa only [complete.receipt] using Meaning.allowance_real charge bound meaning

end Navier.FreeSurfaceResponseEvolutionSource.CompletedSource
