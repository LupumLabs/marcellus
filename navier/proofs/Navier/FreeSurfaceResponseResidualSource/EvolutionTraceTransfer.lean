import Navier.FreeSurfaceResponseResidualSource.CompletedEvolution

/-! A common reference trace carries root uncertainty across an endpoint join. -/

namespace Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer

open Set MeasureTheory Navier.Semantics FreeSurfaceModeStateSpace
open TraversalContext ChargeWitness PhysicalChargeLedgerPhase PhysicalPath CompletedEvolution
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem endpoint_error_le_cataloguePathEnergy {receipt : Receipt} {setup : SetupWitness receipt}
    (reference : SameDataWeakReference setup) (time : ℝ) (inside : time ∈ Icc 0 (originalDuration receipt)) :
    (∑ mode : Fin 3, ‖errorState reference mode time‖^2) ≤ cataloguePathEnergy reference := by
  have continuous : ContinuousOn (fun t => ∑ mode : Fin 3, ‖errorState reference mode t‖^2)
      (Icc 0 (originalDuration receipt)) := by
    apply continuousOn_finsetSum
    intro mode _
    exact ((reference.continuous mode).sub (candidateState_continuous setup mode).continuousOn).norm.pow 2
  have bounded := (isCompact_Icc.image_of_continuousOn continuous).bddAbove
  have stateBound := le_csSup bounded ⟨time, inside, rfl⟩
  have nonnegative : 0 ≤ ∫ t in (0 : ℝ)..originalDuration receipt, ∑ mode : Fin 3,
      ‖formVelocity _ (Navier.FreeSurfaceResponse.responseBand.frequency mode) (errorForm reference mode t)‖^2 :=
    intervalIntegral.integral_nonneg_of_forall (duration_positive setup).le
      (fun t => Finset.sum_nonneg (fun mode _ => sq_nonneg _))
  unfold cataloguePathEnergy
  linarith

variable {E : Fin 3 → Type*} [∀ mode, NormedAddCommGroup (E mode)]

theorem checked_endpoint_join (referenceLeft referenceRight candidateLeft candidateRight : ∀ mode, E mode)
    (sameReference : ∀ mode, referenceRight mode = referenceLeft mode)
    (join : ∀ mode, candidateRight mode = candidateLeft mode) :
    (∑ mode : Fin 3, ‖referenceRight mode - candidateRight mode‖^2) =
      ∑ mode : Fin 3, ‖referenceLeft mode - candidateLeft mode‖^2 := by
  apply Finset.sum_congr rfl
  intro mode _
  rw [sameReference mode, join mode]

theorem charged_endpoint_join (referenceLeft referenceRight candidateLeft candidateRight : ∀ mode, E mode)
    (sameReference : ∀ mode, referenceRight mode = referenceLeft mode) :
    (∑ mode : Fin 3, ‖referenceRight mode - candidateRight mode‖^2) ≤
      2 * (∑ mode : Fin 3, ‖referenceLeft mode - candidateLeft mode‖^2) +
        2 * (∑ mode : Fin 3, ‖candidateLeft mode - candidateRight mode‖^2) := by
  have pointwise (mode : Fin 3) : ‖referenceRight mode - candidateRight mode‖^2 ≤
      2 * ‖referenceLeft mode - candidateLeft mode‖^2 +
        2 * ‖candidateLeft mode - candidateRight mode‖^2 := by
    rw [sameReference mode]
    have identity : referenceLeft mode - candidateRight mode =
        (referenceLeft mode - candidateLeft mode) + (candidateLeft mode - candidateRight mode) := by abel
    rw [identity]
    have triangle := norm_add_le (referenceLeft mode - candidateLeft mode) (candidateLeft mode - candidateRight mode)
    nlinarith [norm_nonneg ((referenceLeft mode - candidateLeft mode) + (candidateLeft mode - candidateRight mode)),
      norm_nonneg (referenceLeft mode - candidateLeft mode), norm_nonneg (candidateLeft mode - candidateRight mode),
      sq_nonneg (‖referenceLeft mode - candidateLeft mode‖ - ‖candidateLeft mode - candidateRight mode‖)]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (fun mode (_ : mode ∈ Finset.univ) => pointwise mode)

theorem checked_root_uncertainty (referenceLeft referenceRight candidateLeft candidateRight : ∀ mode, E mode)
    (E0 priorCharge : ℝ) (sameReference : ∀ mode, referenceRight mode = referenceLeft mode)
    (join : ∀ mode, candidateRight mode = candidateLeft mode)
    (previous : (∑ mode : Fin 3, ‖referenceLeft mode - candidateLeft mode‖^2) ≤ 4 * E0 + priorCharge) :
    (∑ mode : Fin 3, ‖referenceRight mode - candidateRight mode‖^2) ≤ 4 * E0 + priorCharge := by
  rw [checked_endpoint_join referenceLeft referenceRight candidateLeft candidateRight sameReference join]
  exact previous

theorem charged_root_uncertainty (referenceLeft referenceRight candidateLeft candidateRight : ∀ mode, E mode)
    (E0 priorCharge joinCharge : ℝ) (sameReference : ∀ mode, referenceRight mode = referenceLeft mode)
    (previous : (∑ mode : Fin 3, ‖referenceLeft mode - candidateLeft mode‖^2) ≤ 4 * E0 + priorCharge)
    (charged : (∑ mode : Fin 3, ‖candidateLeft mode - candidateRight mode‖^2) ≤ joinCharge) :
    (∑ mode : Fin 3, ‖referenceRight mode - candidateRight mode‖^2) ≤
      8 * E0 + 2 * priorCharge + 2 * joinCharge := by
  have transfer := charged_endpoint_join referenceLeft referenceRight candidateLeft candidateRight sameReference
  linarith

end Navier.FreeSurfaceResponseResidualSource.EvolutionTraceTransfer
