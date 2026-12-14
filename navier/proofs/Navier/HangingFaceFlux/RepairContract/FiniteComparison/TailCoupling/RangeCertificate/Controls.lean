import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.FiveCell

/-! Exact controls for the strict signed correlation and the native mass in the transpose. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Controls

open Matrix

/-- Reversing a stream direction preserves strict scalar correlation and makes the scale negative.
For the real vectors `u=1`, `v=-1`, using the direction at unit scale instead gives energy four. -/
theorem negative_correlation :
    StrictCorrelation 1 1 (-1) ∧ (‖(1 : ℝ) - ((-1 : ℝ) / 1) • (-1 : ℝ)‖ ^ 2 = 0) ∧
      ‖(1 : ℝ) - (1 : ℝ) • (-1 : ℝ)‖ ^ 2 = 4 := by
  norm_num [StrictCorrelation, Real.norm_eq_abs]

/-- At equality the optimized residual is exactly the proposed floor. Zero energies fail
strict scalar correlation even when the arithmetic margin is positive. -/
theorem cutoff_and_zero_energy :
    441 * (341 : ℚ) ^ 2 = 341 * 441 * 341 ∧
    (441 : ℚ) - 341 ^ 2 / 341 = (100 / 441) * 441 ∧
    ¬ StrictCorrelation 441 341 341 ∧ ¬ StrictCorrelation 0 1 1 ∧ ¬ StrictCorrelation 1 0 1 := by
  norm_num [StrictCorrelation]

/-- On the real line, `u = v = 1` has genuine squared norms and pairing equal to one.
With weak space `⊤`, this direction lies outside the feasible streams and the proposed
comparison holds despite strict scalar correlation. -/
theorem strictCorrelation_needs_feasible_stream :
    StrictCorrelation 1 1 1 ∧ ‖(1 : ℝ)‖ ^ 2 = 1 ∧ inner ℝ (1 : ℝ) 1 = 1 ∧
      (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ)ᗮ ∧ (1 : ℝ) ∉ (⊤ : Submodule ℝ ℝ)ᗮ ∧
      minimumError (⊥ : Submodule ℝ ℝ) 0 1 ≤
        (21 / 10 : ℝ) * minimumError (⊤ : Submodule ℝ ℝ)ᗮ 0 1 := by
  norm_num [StrictCorrelation, real_inner_self_eq_norm_sq, minimumError, affineMinimizer]

private def jump : Matrix (Fin 1) (Fin 2) ℚ := !![1, -1]
private def mass : Fin 2 → ℚ := ![1, 1 / 4]

/-- A jump of two traces with coarse and fine areas has an exact kernel test `(1,1)`. Losing
the fine area in the reconstructed field gives physical pairing `3/4` with that test. -/
theorem fine_area_needed :
    jump *ᵥ ![1, 1] = 0 ∧ rangeField mass jump ![1] = ![1, -4] ∧
    massPair mass (rangeField mass jump ![1]) ![1, 1] = 0 ∧
    massPair mass (rangeField (fun _ => 1) jump ![1]) ![1, 1] = 3 / 4 := by
  decide +kernel

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Controls
