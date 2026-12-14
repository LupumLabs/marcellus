import Navier.Semantics.FreeSurfaceWeakFTC

/-! Weighted depth Green identity derived from distributional derivatives,
the proved converse FTC, and its canonical endpoint traces. Smooth stress
coefficients may be used here without restricting the weak field to modes.
-/
namespace Navier.Semantics.FreeSurfaceWeakDepthGreen
open Set MeasureTheory FreeSurfaceWeakInterval FreeSurfaceWeakTrace
open FreeSurfaceWeakPrimitive FreeSurfaceWeakFTC
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

theorem weak_green {u g ψ ψ' : ℝ → ℝ} (h : IsH1Pair u g)
    (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (derivative : ∀ r, HasDerivAt ψ (ψ' r) r) :
    (∫ r in (0:ℝ)..1, u r*ψ' r) + (∫ r in (0:ℝ)..1, g r*ψ r) =
      topFormula u g*ψ 1-bottomFormula u g*ψ 0 := by
  have ig := h1_integrable_right h
  have intervalG : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr ig
  have constantTerm : IntervalIntegrable (fun r => bottomFormula u g*ψ' r) volume 0 1 :=
    (hψ'.intervalIntegrable 0 1).const_mul (bottomFormula u g)
  have primitiveTerm : IntervalIntegrable (fun r => primitive g r*ψ' r) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr
      (((primitive_continuousOn intervalG).mul hψ'.continuousOn).integrableOn_compact
        isCompact_Icc)
  have same : (∫ r, u r*ψ' r ∂depthMeasure) =
      ∫ r, representative u g r*ψ' r ∂depthMeasure := by
    apply integral_congr_ae
    filter_upwards [weak_ftc h] with r hr
    rw [hr]
  simp only [depthIntegral_eq_interval] at same
  have action : (∫ r in (0:ℝ)..1, u r*ψ' r) =
      bottomFormula u g*(ψ 1-ψ 0) +
        (∫ r in (0:ℝ)..1, g r)*ψ 1-(∫ r in (0:ℝ)..1, g r*ψ r) := by
    rw [same]
    simp_rw [representative, add_mul]
    rw [intervalIntegral.integral_add constantTerm primitiveTerm,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => derivative r)
        (hψ'.intervalIntegrable 0 1), primitive_pairing ig hψ hψ' derivative]
    ring
  rw [action, topFormula]
  ring

theorem zero_bottom_top_stress_pairing {u g ψ ψ' : ℝ → ℝ} (h : IsH1Pair u g)
    (bottom : HasZeroBottom u g) (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (derivative : ∀ r, HasDerivAt ψ (ψ' r) r) (topStress : ψ 1 = 0) :
    (∫ r in (0:ℝ)..1, u r*ψ' r) = -(∫ r in (0:ℝ)..1, g r*ψ r) := by
  change bottomFormula u g = 0 at bottom
  have identity := weak_green h hψ hψ' derivative
  rw [topStress, bottom, mul_zero, zero_mul, sub_self] at identity
  linarith

end
end Navier.Semantics.FreeSurfaceWeakDepthGreen
