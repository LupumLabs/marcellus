import Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer

/-! Local two-cell transfer from actual owners, with a common reference trace.
This is not a global clock, history, or sharp long-time estimate. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell

open Set Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse TraversalContext ChargeWitness PhysicalChargeLedgerPhase
open PhysicalPath CompletedEvolution EvolutionTraceTransfer
open free_surface.response.residual

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

def transportState {p q : Point} (samePoint : p = q) (frequency : Frequency) :
    X p frequency ≃ₗᵢ[ℝ] X q frequency := by
  cases samePoint
  exact LinearIsometryEquiv.refl ℝ (X p frequency)

def cellAllowance (receipt : Receipt) (charge : SquaredResidualCharge) : ℝ :=
  4 * ((Readouts.componentQ charge 0 : ℝ) + (Readouts.componentQ charge 1 : ℝ)) +
    8 * originalDuration receipt * (Readouts.componentQ charge 2 : ℝ)

def candidateJoinDiscrepancy {leftReceipt rightReceipt : Receipt}
    (left : SetupWitness leftReceipt) (right : SetupWitness rightReceipt)
    (samePoint : (originalParameters left).semanticPoint = (originalParameters right).semanticPoint) : ℝ :=
  ∑ mode : Fin 3,
    ‖transportState samePoint (responseBand.frequency mode)
        (candidateState left mode (originalDuration leftReceipt)) - candidateState right mode 0‖^2

theorem checked_right_initial {leftReceipt rightReceipt : Receipt}
    {left : SetupWitness leftReceipt} {right : SetupWitness rightReceipt}
    (samePoint : (originalParameters left).semanticPoint = (originalParameters right).semanticPoint)
    (leftReference : SameDataWeakReference left) (rightReference : SameDataWeakReference right)
    (sameReference : ∀ mode, rightReference.state mode 0 = transportState samePoint (responseBand.frequency mode)
      (leftReference.state mode (originalDuration leftReceipt)))
    (join : ∀ mode, candidateState right mode 0 = transportState samePoint (responseBand.frequency mode)
      (candidateState left mode (originalDuration leftReceipt))) :
    initialEnergy rightReference = ∑ mode : Fin 3, ‖errorState leftReference mode (originalDuration leftReceipt)‖^2 := by
  unfold initialEnergy
  apply Finset.sum_congr rfl
  intro mode _
  change ‖rightReference.state mode 0 - candidateState right mode 0‖^2 =
    ‖leftReference.state mode (originalDuration leftReceipt) - candidateState left mode (originalDuration leftReceipt)‖^2
  rw [sameReference mode, join mode, ← map_sub, LinearIsometryEquiv.norm_map]

theorem charged_right_initial {leftReceipt rightReceipt : Receipt}
    {left : SetupWitness leftReceipt} {right : SetupWitness rightReceipt}
    (samePoint : (originalParameters left).semanticPoint = (originalParameters right).semanticPoint)
    (leftReference : SameDataWeakReference left) (rightReference : SameDataWeakReference right)
    (sameReference : ∀ mode, rightReference.state mode 0 = transportState samePoint (responseBand.frequency mode)
      (leftReference.state mode (originalDuration leftReceipt))) :
    initialEnergy rightReference ≤
      2 * (∑ mode : Fin 3, ‖errorState leftReference mode (originalDuration leftReceipt)‖^2) +
        2 * candidateJoinDiscrepancy left right samePoint := by
  have transfer := charged_endpoint_join
    (fun mode => transportState samePoint (responseBand.frequency mode)
      (leftReference.state mode (originalDuration leftReceipt)))
    (fun mode => rightReference.state mode 0)
    (fun mode => transportState samePoint (responseBand.frequency mode)
      (candidateState left mode (originalDuration leftReceipt)))
    (fun mode => candidateState right mode 0) sameReference
  simpa only [initialEnergy, errorState, Pi.sub_apply, candidateJoinDiscrepancy,
    ← map_sub, LinearIsometryEquiv.norm_map] using transfer

theorem finish_two_cell_checked_bound
    (leftReceipt rightReceipt : Receipt) (leftOwner rightOwner : ResidualAssessment)
    (leftCharge rightCharge : SquaredResidualCharge)
    (leftHistory : OwnerHistory.History leftReceipt leftOwner)
    (leftFinished : ResidualAssessment.finish leftOwner = ok (.Complete leftCharge))
    (rightHistory : OwnerHistory.History rightReceipt rightOwner)
    (rightFinished : ResidualAssessment.finish rightOwner = ok (.Complete rightCharge)) :
    ∃ left : SetupWitness leftReceipt, ∃ right : SetupWitness rightReceipt,
      CompletedComponent.Meaning left leftCharge ∧ CompletedComponent.Meaning right rightCharge ∧
      ∀ (samePoint : (originalParameters left).semanticPoint = (originalParameters right).semanticPoint)
        (leftReference : SameDataWeakReference left) (rightReference : SameDataWeakReference right) (E0 : ℝ),
        initialEnergy leftReference ≤ E0 →
        (∀ mode, rightReference.state mode 0 = transportState samePoint (responseBand.frequency mode)
          (leftReference.state mode (originalDuration leftReceipt))) →
        (∀ mode, candidateState right mode 0 = transportState samePoint (responseBand.frequency mode)
          (candidateState left mode (originalDuration leftReceipt))) →
        cataloguePathEnergy rightReference ≤
          4 * (4 * E0 + cellAllowance leftReceipt leftCharge) + cellAllowance rightReceipt rightCharge := by
  obtain ⟨left, leftMeaning, leftBound⟩ :=
    finish_conditional_evolution_bound leftReceipt leftOwner leftCharge leftHistory leftFinished
  obtain ⟨right, rightMeaning, rightBound⟩ :=
    finish_conditional_evolution_bound rightReceipt rightOwner rightCharge rightHistory rightFinished
  refine ⟨left, right, leftMeaning, rightMeaning, ?_⟩
  intro samePoint leftReference rightReference E0 initial sameReference join
  have certifiedLeft : cataloguePathEnergy leftReference ≤ 4 * E0 + cellAllowance leftReceipt leftCharge := by
    simpa only [cellAllowance, add_assoc] using leftBound leftReference E0 initial
  have endpoint := endpoint_error_le_cataloguePathEnergy leftReference (originalDuration leftReceipt)
    ⟨(duration_positive left).le, le_rfl⟩
  have rightInitial : initialEnergy rightReference ≤ 4 * E0 + cellAllowance leftReceipt leftCharge := by
    rw [checked_right_initial samePoint leftReference rightReference sameReference join]
    exact endpoint.trans certifiedLeft
  simpa only [cellAllowance, add_assoc] using
    rightBound rightReference (4 * E0 + cellAllowance leftReceipt leftCharge) rightInitial

theorem finish_two_cell_charged_bound
    (leftReceipt rightReceipt : Receipt) (leftOwner rightOwner : ResidualAssessment)
    (leftCharge rightCharge : SquaredResidualCharge)
    (leftHistory : OwnerHistory.History leftReceipt leftOwner)
    (leftFinished : ResidualAssessment.finish leftOwner = ok (.Complete leftCharge))
    (rightHistory : OwnerHistory.History rightReceipt rightOwner)
    (rightFinished : ResidualAssessment.finish rightOwner = ok (.Complete rightCharge)) :
    ∃ left : SetupWitness leftReceipt, ∃ right : SetupWitness rightReceipt,
      CompletedComponent.Meaning left leftCharge ∧ CompletedComponent.Meaning right rightCharge ∧
      ∀ (samePoint : (originalParameters left).semanticPoint = (originalParameters right).semanticPoint)
        (leftReference : SameDataWeakReference left) (rightReference : SameDataWeakReference right) (E0 J : ℝ),
        initialEnergy leftReference ≤ E0 →
        (∀ mode, rightReference.state mode 0 = transportState samePoint (responseBand.frequency mode)
          (leftReference.state mode (originalDuration leftReceipt))) →
        candidateJoinDiscrepancy left right samePoint ≤ J →
        cataloguePathEnergy rightReference ≤
          4 * (2 * (4 * E0 + cellAllowance leftReceipt leftCharge) + 2 * J) +
            cellAllowance rightReceipt rightCharge := by
  obtain ⟨left, leftMeaning, leftBound⟩ :=
    finish_conditional_evolution_bound leftReceipt leftOwner leftCharge leftHistory leftFinished
  obtain ⟨right, rightMeaning, rightBound⟩ :=
    finish_conditional_evolution_bound rightReceipt rightOwner rightCharge rightHistory rightFinished
  refine ⟨left, right, leftMeaning, rightMeaning, ?_⟩
  intro samePoint leftReference rightReference E0 J initial sameReference charged
  have certifiedLeft : cataloguePathEnergy leftReference ≤ 4 * E0 + cellAllowance leftReceipt leftCharge := by
    simpa only [cellAllowance, add_assoc] using leftBound leftReference E0 initial
  have endpoint := (endpoint_error_le_cataloguePathEnergy leftReference (originalDuration leftReceipt)
    ⟨(duration_positive left).le, le_rfl⟩).trans certifiedLeft
  have transfer := charged_right_initial samePoint leftReference rightReference sameReference
  have rightInitial : initialEnergy rightReference ≤
      2 * (4 * E0 + cellAllowance leftReceipt leftCharge) + 2 * J := by
    linarith
  simpa only [cellAllowance, add_assoc] using
    rightBound rightReference (2 * (4 * E0 + cellAllowance leftReceipt leftCharge) + 2 * J) rightInitial

end
end Navier.FreeSurfaceResponseResidualSource.CompletedEvolutionTwoCell
