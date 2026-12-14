import Mhd.Hall.Reversal.Companion

/-! What a full-field bound implies for a normalized incident wave. -/

namespace Mhd.HallReversal

open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Orthogonal readout separates amplitude error from mass outside the chosen pair. -/
theorem projection_error (E : PairState →ₗᵢ[ℂ] X) (v : X) (w z : PairState)
    (proj : ∀ x, ⟪v - E w, E x⟫_ℂ = 0) :
    ‖v - E z‖ ^ 2 = ‖v - E w‖ ^ 2 + ‖w - z‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) (v - E w) (E (w - z))
  rw [proj, map_zero, mul_zero, add_zero, E.norm_map, map_sub, sub_add_sub_cancel] at h
  exact h

/-- Physical loss is measured independently and assumed to close the microscopic
balance. Its uncertainty from the model scales linearly in full-field error. -/
theorem loss_error {ω d h t : ℝ} {z : ℝ → PairState}
    (hz : CompanionFlow ω d h z) (hd : 0 ≤ d) (ht : 0 ≤ t) (unit : ‖z 0‖ = 1)
    (E : PairState →ₗᵢ[ℂ] X) (v : X) {loss : ℝ} (hl : 0 ≤ loss)
    (balance : ‖v‖ ^ 2 + loss = 1) :
    |loss - 2 * d * ∫ s in (0 : ℝ)..t, ‖z s 1‖ ^ 2| ≤ 2 * ‖v - E (z t)‖ := by
  have hv : ‖v‖ ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
  have hw := (hz.norm_le hd ht).trans_eq unit
  have gap := abs_norm_sub_norm_le v (E (z t))
  rw [E.norm_map] at gap
  rw [← hz.loss, unit, show loss - (1 ^ 2 - ‖z t‖ ^ 2) =
    -(‖v‖ - ‖z t‖) * (‖v‖ + ‖z t‖) by linarith,
    abs_mul, abs_neg, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  exact mul_le_mul (by linarith) gap (abs_nonneg _) (by norm_num)

end Mhd.HallReversal
