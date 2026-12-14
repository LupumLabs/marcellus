import Navier.FreeSurfaceResponseEvolutionSource.CompletedSource
import Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell

/-! The native allowance closes the conditional analytic one-cell and local
two-cell estimates. Actual histories and finish calls derive both setups.
Weak references, their original initial error and the local join remain
explicit; no global trajectory or iteration statement is asserted. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution

open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseResidualSource
open TraversalContext ChargeWitness PhysicalChargeLedgerPhase PhysicalPath
open CompletedEvolution CompletedEvolutionTwoCell
open free_surface.response free_surface.response.residual

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

private theorem original_receipt (receipt : TraversalContext.Receipt) (owner : ResidualAssessment)
    (charge : residual.SquaredResidualCharge) (history : OwnerHistory.History receipt owner)
    (finished : ResidualAssessment.finish owner = ok (.Complete charge)) : charge.receipt = receipt := by
  obtain ⟨_,_,complete⟩ := OwnerHistory.finish_successful receipt owner charge history finished
  exact complete.receipt

private theorem native_allowance (receipt : TraversalContext.Receipt) (owner : ResidualAssessment)
    (charge : residual.SquaredResidualCharge) (history : OwnerHistory.History receipt owner)
    (finished : ResidualAssessment.finish owner = ok (.Complete charge))
    (bound : evolution.EvolutionEnergyBound) (meaning : Meaning.Contract charge bound) :
    (Meaning.allowanceQ bound : ℝ) = cellAllowance receipt charge := by
  simpa only [original_receipt receipt owner charge history finished,cellAllowance] using
    Meaning.allowance_real charge bound meaning

theorem finish_evolution_energy_bound (receipt : TraversalContext.Receipt) (owner : ResidualAssessment)
    (charge : residual.SquaredResidualCharge) (history : OwnerHistory.History receipt owner)
    (finished : ResidualAssessment.finish owner = ok (.Complete charge))
    (budget after : Budget) (bound : evolution.EvolutionEnergyBound)
    (constructed : evolution.SquaredResidualCharge.evolution_energy_bound charge budget = ok (.Ok bound,after)) :
    ∃ setup : SetupWitness receipt, CompletedComponent.Meaning setup charge ∧ Meaning.Contract charge bound ∧
      ∀ (reference : SameDataWeakReference setup) (E0 : ℝ), initialEnergy reference ≤ E0 →
        cataloguePathEnergy reference ≤ 4*E0+(Meaning.allowanceQ bound : ℝ) := by
  obtain ⟨setup,component,energy⟩ :=
    finish_conditional_evolution_bound receipt owner charge history finished
  have meaning := Meaning.successful charge budget after bound constructed
  have allowance := native_allowance receipt owner charge history finished bound meaning
  refine ⟨setup,component,meaning,?_⟩
  intro reference E0 initial
  simpa only [allowance,cellAllowance,add_assoc] using energy reference E0 initial

theorem finish_two_cell_checked_bound
    (leftReceipt rightReceipt : TraversalContext.Receipt) (leftOwner rightOwner : ResidualAssessment)
    (leftCharge rightCharge : residual.SquaredResidualCharge)
    (leftHistory : OwnerHistory.History leftReceipt leftOwner)
    (leftFinished : ResidualAssessment.finish leftOwner = ok (.Complete leftCharge))
    (rightHistory : OwnerHistory.History rightReceipt rightOwner)
    (rightFinished : ResidualAssessment.finish rightOwner = ok (.Complete rightCharge))
    (leftBudget leftAfter rightBudget rightAfter : Budget)
    (leftBound rightBound : evolution.EvolutionEnergyBound)
    (leftConstructed : evolution.SquaredResidualCharge.evolution_energy_bound leftCharge leftBudget = ok (.Ok leftBound,leftAfter))
    (rightConstructed : evolution.SquaredResidualCharge.evolution_energy_bound rightCharge rightBudget = ok (.Ok rightBound,rightAfter)) :
    ∃ left : SetupWitness leftReceipt, ∃ right : SetupWitness rightReceipt,
      CompletedComponent.Meaning left leftCharge ∧ CompletedComponent.Meaning right rightCharge ∧
      Meaning.Contract leftCharge leftBound ∧ Meaning.Contract rightCharge rightBound ∧
      ∀ (samePoint : (originalParameters left).semanticPoint = (originalParameters right).semanticPoint)
        (leftReference : SameDataWeakReference left) (rightReference : SameDataWeakReference right) (E0 : ℝ),
        initialEnergy leftReference ≤ E0 →
        (∀ mode, rightReference.state mode 0 = transportState samePoint (responseBand.frequency mode)
          (leftReference.state mode (originalDuration leftReceipt))) →
        (∀ mode, candidateState right mode 0 = transportState samePoint (responseBand.frequency mode)
          (candidateState left mode (originalDuration leftReceipt))) →
        cataloguePathEnergy rightReference ≤
          4*(4*E0+(Meaning.allowanceQ leftBound : ℝ))+(Meaning.allowanceQ rightBound : ℝ) := by
  obtain ⟨left,right,leftComponent,rightComponent,energy⟩ :=
    CompletedEvolutionTwoCell.finish_two_cell_checked_bound leftReceipt rightReceipt leftOwner rightOwner
      leftCharge rightCharge leftHistory leftFinished rightHistory rightFinished
  have leftMeaning := Meaning.successful leftCharge leftBudget leftAfter leftBound leftConstructed
  have rightMeaning := Meaning.successful rightCharge rightBudget rightAfter rightBound rightConstructed
  have leftAllowance := native_allowance leftReceipt leftOwner leftCharge leftHistory leftFinished leftBound leftMeaning
  have rightAllowance := native_allowance rightReceipt rightOwner rightCharge rightHistory rightFinished rightBound rightMeaning
  refine ⟨left,right,leftComponent,rightComponent,leftMeaning,rightMeaning,?_⟩
  intro samePoint leftReference rightReference E0 initial sameReference join
  simpa only [leftAllowance,rightAllowance] using
    energy samePoint leftReference rightReference E0 initial sameReference join

theorem finish_two_cell_charged_bound
    (leftReceipt rightReceipt : TraversalContext.Receipt) (leftOwner rightOwner : ResidualAssessment)
    (leftCharge rightCharge : residual.SquaredResidualCharge)
    (leftHistory : OwnerHistory.History leftReceipt leftOwner)
    (leftFinished : ResidualAssessment.finish leftOwner = ok (.Complete leftCharge))
    (rightHistory : OwnerHistory.History rightReceipt rightOwner)
    (rightFinished : ResidualAssessment.finish rightOwner = ok (.Complete rightCharge))
    (leftBudget leftAfter rightBudget rightAfter : Budget)
    (leftBound rightBound : evolution.EvolutionEnergyBound)
    (leftConstructed : evolution.SquaredResidualCharge.evolution_energy_bound leftCharge leftBudget = ok (.Ok leftBound,leftAfter))
    (rightConstructed : evolution.SquaredResidualCharge.evolution_energy_bound rightCharge rightBudget = ok (.Ok rightBound,rightAfter)) :
    ∃ left : SetupWitness leftReceipt, ∃ right : SetupWitness rightReceipt,
      CompletedComponent.Meaning left leftCharge ∧ CompletedComponent.Meaning right rightCharge ∧
      Meaning.Contract leftCharge leftBound ∧ Meaning.Contract rightCharge rightBound ∧
      ∀ (samePoint : (originalParameters left).semanticPoint = (originalParameters right).semanticPoint)
        (leftReference : SameDataWeakReference left) (rightReference : SameDataWeakReference right) (E0 J : ℝ),
        initialEnergy leftReference ≤ E0 →
        (∀ mode, rightReference.state mode 0 = transportState samePoint (responseBand.frequency mode)
          (leftReference.state mode (originalDuration leftReceipt))) →
        candidateJoinDiscrepancy left right samePoint ≤ J →
        cataloguePathEnergy rightReference ≤
          4*(2*(4*E0+(Meaning.allowanceQ leftBound : ℝ))+2*J)+(Meaning.allowanceQ rightBound : ℝ) := by
  obtain ⟨left,right,leftComponent,rightComponent,energy⟩ :=
    CompletedEvolutionTwoCell.finish_two_cell_charged_bound leftReceipt rightReceipt leftOwner rightOwner
      leftCharge rightCharge leftHistory leftFinished rightHistory rightFinished
  have leftMeaning := Meaning.successful leftCharge leftBudget leftAfter leftBound leftConstructed
  have rightMeaning := Meaning.successful rightCharge rightBudget rightAfter rightBound rightConstructed
  have leftAllowance := native_allowance leftReceipt leftOwner leftCharge leftHistory leftFinished leftBound leftMeaning
  have rightAllowance := native_allowance rightReceipt rightOwner rightCharge rightHistory rightFinished rightBound rightMeaning
  refine ⟨left,right,leftComponent,rightComponent,leftMeaning,rightMeaning,?_⟩
  intro samePoint leftReference rightReference E0 J initial sameReference charged
  simpa only [leftAllowance,rightAllowance] using
    energy samePoint leftReference rightReference E0 J initial sameReference charged

end
end Navier.FreeSurfaceResponseEvolutionSource.CertifiedEvolution
