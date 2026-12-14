import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ResidualSchur
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.TraceCoordinates

/-! The exact trace decomposition supplies the whole domain of the residual Schur test. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup X] [Module ℝ X]

/-- Test the complete trace-constrained field space using any correction into the
zero-quotient block. The field map and trace map must already describe the registered
bubble-constrained domain and its native loads. -/
theorem strict_floor_of_trace_schur
    (G W : Submodule ℝ H) [G.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hGW : G ≤ W)
    (ρ : ℝ) (trace : X →ₗ[ℝ] LocalQuotients ℝ) (lift : LocalQuotients ℝ →ₗ[ℝ] X)
    (hlift : ∀ t, trace (lift t) = t) (field : X →ₗ[ℝ] H) {θ : ℝ} (hθ : θ < 11 / 40) :
    let U := trace.ker.map field
    let S := ((traceLoads ρ).comp trace).ker.map field
    let R := field.comp (lift.comp (liftTrace ρ))
    ∀ (correction : (Fin 15 → ℝ) →ₗ[ℝ] U) (g : (Fin 15 → ℝ) →ₗ[ℝ] G)
      (cross defect : (Fin 15 → ℝ) → ℝ),
      let V := correctedComplement U R correction
      (∀ u ∈ U, (11 / 40 : ℝ) * ‖u‖ ^ 2 ≤ ‖G.starProjection u‖ ^ 2) →
      (∀ u ∈ U, ∀ z, |computedShiftedCross θ u (V z) (g z : H)| ≤ cross z * ‖u‖) →
      (∀ z, ‖gradientResidual G (V z) (g z : H)‖ ≤ defect z) →
      (∀ z ≠ 0, 0 < residualSchurLower θ (11 / 40 - θ) (V z) (g z : H) (cross z) (defect z)) →
      ∀ s ∈ S, s ≠ 0 → θ * ‖s‖ ^ 2 < ‖W.starProjection s‖ ^ 2 := by
  dsimp only
  intro correction g cross defect hlocal hcross hresidual hlower s hs hs₀
  let U := trace.ker.map field
  let R := field.comp (lift.comp (liftTrace ρ))
  let V := correctedComplement U R correction
  have hcover : ((traceLoads ρ).comp trace).ker.map field ≤ U ⊔ V.range := by
    change _ ≤ U ⊔ (correctedComplement U R correction).range
    rw [sup_range_correctedComplement]
    exact (map_constrainedKernel_eq_sup_range ρ trace lift hlift field).le
  have hshift (u : H) (hu : u ∈ U) :
      (11 / 40 - θ) * ‖u‖ ^ 2 ≤ shiftedProjectionForm G θ u := by
    unfold shiftedProjectionForm
    linarith only [hlocal u hu]
  exact (strictFloor_of_residualSchur G V g hcover (sub_pos.mpr hθ) hshift
    cross defect hcross hresidual hlower hs hs₀).trans_le (projection_sq_mono hGW s)

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
