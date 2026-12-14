import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical

/-! Exact controls for the three premises in polynomial continuation. -/

namespace Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

open Polynomial
open scoped Polynomial.Bivariate

noncomputable section

private def zeroFlux : Flux := ⟨0, 0⟩

private def xPoly : ℝ[X][Y] := C X

private def yPoly : ℝ[X][Y] := Y

private theorem rt0_diagonal : (⟨xPoly, -yPoly⟩ : Flux).IsRT 0 := by
  constructor
  · intro i j h
    rcases h with h | h
    · have hi : 1 ≠ i := by omega
      by_cases hj : j = 0
      · simp [xPoly, coeff_X, hi, hj]
      · simp [xPoly, coeff_C, hj]
    · have hj : j ≠ 0 := by omega
      simp [xPoly, coeff_C, hj]
  · intro i j h
    rcases h with h | h
    · have hi : i ≠ 0 := by omega
      by_cases hj : 1 = j
      · simp [yPoly, coeff_X, coeff_one, hi, hj]
      · simp [yPoly, coeff_X, hj]
    · have hj : 1 ≠ j := by omega
      simp [yPoly, coeff_X, hj]

/-- Across a vertical edge, the RT₀ field `(x, -y)` and zero share the full normal
trace and both differential polynomials. The full tangential traces differ despite
zero tangential mean on the symmetric segment. -/
theorem normal_and_tangent_mean_do_not_determine_piece :
    ∃ p : Flux, p.IsRT 0 ∧ p.divergence = 0 ∧ p.curl = 0 ∧
      p.verticalTrace.1 = 0 ∧
      (∫ t in (-1 : ℝ)..1, p.verticalTrace.2.eval t) = 0 ∧
      p.verticalTrace.2 ≠ 0 := by
  refine ⟨⟨xPoly, -yPoly⟩, rt0_diagonal, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Flux.divergence, xPoly, yPoly]
  · simp [Flux.curl, xPoly, yPoly]
  · simp [Flux.verticalTrace, xPoly, Bivariate.swap_X]
  · simp only [Flux.verticalTrace, yPoly, map_neg, Bivariate.swap_Y, coeff_neg, coeff_C_zero,
      eval_neg, eval_X]
    rw [intervalIntegral.integral_neg (f := fun t : ℝ => t), integral_id]
    norm_num
  · simp [Flux.verticalTrace, yPoly, Bivariate.swap_Y]

/-- A change of load across the split allows distinct curl-free pieces with matching
normal and tangential traces. -/
theorem full_trace_and_zero_curl_do_not_determine_load :
    ∃ p q : Flux, p.horizontalTrace = q.horizontalTrace ∧
      p.curl = 0 ∧ q.curl = 0 ∧ p.divergence ≠ q.divergence := by
  refine ⟨⟨0, yPoly⟩, zeroFlux, ?_, ?_, ?_, ?_⟩
  · simp [Flux.horizontalTrace, zeroFlux, yPoly, coeff_X]
  · simp [Flux.curl, yPoly]
  · simp [Flux.curl, zeroFlux]
  · simp [Flux.divergence, yPoly, zeroFlux]

/-- Full traces and common divergence still leave an invisible shear if the detector
omits the cell curl. -/
theorem full_trace_and_zero_divergence_do_not_determine_curl :
    ∃ p q : Flux, p.horizontalTrace = q.horizontalTrace ∧
      p.divergence = 0 ∧ q.divergence = 0 ∧ p.curl ≠ q.curl := by
  refine ⟨⟨yPoly, 0⟩, zeroFlux, ?_, ?_, ?_, ?_⟩
  · simp [Flux.horizontalTrace, zeroFlux, yPoly, coeff_X]
  · simp [Flux.divergence, yPoly]
  · simp [Flux.divergence, zeroFlux]
  · simp [Flux.curl, yPoly, zeroFlux]

/-- The two half-edge jump integrals cancel, but the physical detector sees each half. -/
theorem opposite_half_jump_integrals_detected :
    ∃ p : TargetGap.Child → Flux,
      (∀ c, (p c).IsRT 0 ∧ (p c).divergence = 0 ∧ (p c).curl = 0) ∧
      (∀ j : Fin 2, (p (0, j)).verticalTrace.1 = (p (1, j)).verticalTrace.1) ∧
      (∀ i : Fin 2, (p (i, 0)).horizontalTrace.2 = (p (i, 1)).horizontalTrace.2) ∧
      (∫ y in (0 : ℝ)..1/2, verticalJump p 0 y) = -1/8 ∧
      (∫ y in (1/2 : ℝ)..1, verticalJump p 1 y) = 1/8 ∧
      ¬ DetectorVanishes p := by
  let p (c : TargetGap.Child) : Flux := if c.1 = 0 then ⟨xPoly, -yPoly⟩ else zeroFlux
  have hj (j : Fin 2) (y : ℝ) : verticalJump p j y = y - 1/2 := by
    simp [verticalJump, p, Flux.eval, scalarEval, yPoly, zeroFlux]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c.1 = 0
    · simp only [p, hc, if_pos]
      exact ⟨rt0_diagonal, by simp [Flux.divergence, xPoly, yPoly],
        by simp [Flux.curl, xPoly, yPoly]⟩
    · simp [p, hc, zeroFlux, Flux.IsRT, separateDegreeLE, Flux.divergence, Flux.curl]
  · intro j
    simp [p, Flux.verticalTrace, xPoly, zeroFlux, Bivariate.swap_X]
  · intro i
    rfl
  · simp_rw [hj]
    rw [intervalIntegral.integral_sub (f := fun y : ℝ => y) (g := fun _ => (1/2 : ℝ))
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
    norm_num [integral_id]
  · simp_rw [hj]
    rw [intervalIntegral.integral_sub (f := fun y : ℝ => y) (g := fun _ => (1/2 : ℝ))
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
    norm_num [integral_id]
  · intro h
    have hv := detector_vertical h 0 (1/4) (by norm_num [TargetGap.lo, TargetGap.hi])
    norm_num [hj] at hv

end
end Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
