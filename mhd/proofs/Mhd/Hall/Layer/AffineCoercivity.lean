import Mhd.Hall.Layer.DualFlux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Coercivity of the affine flux pairing
-/

namespace Mhd.HallLayer.DualFlux

open Finset MeasureTheory

private theorem affine_square_integral (q : ℕ → ℝ) (i : ℕ) :
    (∫ s in (0 : ℝ)..1, affine q i s * affine q i s) =
      (q i - q (i + 1)) ^ 2 / 12 + ((q i + q (i + 1)) / 2) ^ 2 := by
  have he (s : ℝ) : affine q i s * affine q i s =
      q i ^ 2 + s * (2 * q i * (q (i + 1) - q i)) + s ^ 2 * (q i - q (i + 1)) ^ 2 := by
    unfold affine
    ring
  simp_rw [he]
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_pow, integral_id, smul_eq_mul]
  norm_num
  ring

/-- The cell midpoint contributes a nonnegative square in addition to the jump term. -/
theorem pairing_lower {N : ℕ} {ε a : ℝ} {ρ : ℕ → ℝ → ℝ} {q : ℕ → ℝ}
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hint : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (lower : ∀ i < N, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s) :
    ε * a / 12 * (∑ i ∈ range N, (q i - q (i + 1)) ^ 2) ≤ pairing N ε ρ q q := by
  rw [mul_sum, pairing]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hc : Continuous (fun s ↦ affine q i s * affine q i s) := by unfold affine; fun_prop
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((hc.intervalIntegrable 0 1).const_mul a) ((hint i hi').mul_continuousOn hc.continuousOn)
    (fun s hs ↦ mul_le_mul_of_nonneg_right (lower i hi' s hs) (mul_self_nonneg _))
  rw [intervalIntegral.integral_const_mul, affine_square_integral] at hm
  calc
    _ = ε * (a * ((q i - q (i + 1)) ^ 2 / 12)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) ha).trans hm) hε

end Mhd.HallLayer.DualFlux
