import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingSchur

/-! Change the shift using both responses for the same mixed column. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Submodule ℝ E}

open MovingSchur (inverse_image_error)

private theorem response_difference (K : U →ₗ[ℝ] E) (step : ℝ) (b : E) (low high : U)
    (lowSolved : K low + step • (low : E) = b) (highSolved : K high = b) :
    K (high - low) = step • (low : E) := by
  rw [map_sub, highSolved, ← lowSolved, add_sub_cancel_left]

/-- With fixed mass-orthogonal coordinates, the mixed load is unchanged by the shift.
The increase in its response cost includes the high-shift error energy. -/
theorem response_shift_cost (K : U →ₗ[ℝ] E)
    (symmetric : ∀ u v : U, inner ℝ (K u) (v : E) = inner ℝ (K v) (u : E))
    (step : ℝ) (b : E) (low high : U)
    (lowSolved : K low + step • (low : E) = b) (highSolved : K high = b) :
    inner ℝ b (high : E) = inner ℝ b (low : E) + step * ‖(low : E)‖ ^ 2 +
      inner ℝ (K (high - low)) ((high - low : U) : E) := by
  have diff := response_difference K step b low high lowSolved highSolved
  have paired :
      inner ℝ b ((high - low : U) : E) = step * ‖(low : E)‖ ^ 2 +
        inner ℝ (K (high - low)) ((high - low : U) : E) := by
    rw [← lowSolved, inner_add_left, symmetric low (high - low), diff]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [Submodule.coe_sub, inner_sub_right] at paired
  rw [Submodule.coe_sub]
  linarith only [paired]

/-- Enclose the high-shift Schur score using the old solution norm and the new
coercivity. The upper comparison omits the additional response cost. -/
theorem schur_shift_bounds (K : U →ₗ[ℝ] E) {floor step : ℝ}
    (floorPos : 0 < floor) (stepNonnegative : 0 ≤ step)
    (coercive : ∀ u : U, floor * ‖(u : E)‖ ^ 2 ≤ inner ℝ (K u) (u : E))
    (symmetric : ∀ u v : U, inner ℝ (K u) (v : E) = inner ℝ (K v) (u : E))
    (b : E) (low high : U)
    (lowSolved : K low + step • (low : E) = b) (highSolved : K high = b)
    (retained quotientMass : ℝ) :
    let lowSchur := retained - inner ℝ b (low : E)
    let highSchur := retained - step * quotientMass - inner ℝ b (high : E)
    lowSchur - step * quotientMass - step * (1 + step / floor) * ‖(low : E)‖ ^ 2 ≤ highSchur ∧
      highSchur ≤ lowSchur - step * quotientMass := by
  dsimp only
  let d := high - low
  have diff : K d = step • (low : E) := response_difference K step b low high lowSolved highSolved
  have residual : ‖K d‖ = step * ‖(low : E)‖ := by
    rw [diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg stepNonnegative]
  have error : ‖(d : E)‖ ≤ (step * ‖(low : E)‖) / floor := by
    have bound := inverse_image_error K floorPos coercive high low
    rw [← map_sub, ← Submodule.coe_sub] at bound
    change ‖(d : E)‖ ≤ ‖K d‖ / floor at bound
    rwa [residual] at bound
  have energyLower : 0 ≤ inner ℝ (K d) (d : E) :=
    (mul_nonneg floorPos.le (sq_nonneg _)).trans (coercive d)
  have energyUpper : inner ℝ (K d) (d : E) ≤ (step * step / floor) * ‖(low : E)‖ ^ 2 := by
    calc
      _ ≤ ‖K d‖ * ‖(d : E)‖ := real_inner_le_norm _ _
      _ ≤ (step * ‖(low : E)‖) * ((step * ‖(low : E)‖) / floor) := by
        rw [residual]
        exact mul_le_mul_of_nonneg_left error (mul_nonneg stepNonnegative (norm_nonneg _))
      _ = _ := by ring
  have exactCost := response_shift_cost K symmetric step b low high lowSolved highSolved
  change inner ℝ b (high : E) = inner ℝ b (low : E) + step * ‖(low : E)‖ ^ 2 +
    inner ℝ (K d) (d : E) at exactCost
  constructor
  · have factor : step * (1 + step / floor) = step + step * step / floor := by ring
    rw [factor, add_mul]
    linarith only [exactCost, energyUpper]
  · linarith only [exactCost, energyLower, mul_nonneg stepNonnegative (sq_nonneg ‖(low : E)‖)]

namespace ShiftControls

/-- On this positive contraction the bare shift predicts the wrong sign.
The eliminated block reaches the local floor and the response correction is sharp. -/
theorem bare_shift_false_pass :
    (∀ u q : ℝ,
      (1 / 5 : ℝ) * (u ^ 2 + q ^ 2) ≤ 11 / 40 * u ^ 2 + 2 * (9 / 200) * u * q + 33 / 100 * q ^ 2 ∧
      11 / 40 * u ^ 2 + 2 * (9 / 200) * u * q + 33 / 100 * q ^ 2 ≤ u ^ 2 + q ^ 2) ∧
    (0 : ℝ) < (1 / 10 - 9 / 200) - 1 / 25 ∧
    (3 / 50 : ℝ) - (9 / 200) * 9 = (1 / 10 - 9 / 200) - (1 / 25) * (1 + 9) ∧
    (3 / 50 : ℝ) - (9 / 200) * 9 < 0 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro u q
  exact ⟨by nlinarith only [sq_nonneg u, sq_nonneg q, sq_nonneg (u + q)],
    by nlinarith only [sq_nonneg u, sq_nonneg q, sq_nonneg (u - q)]⟩

end ShiftControls

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
