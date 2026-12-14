import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Contraction

/-! Small controls for the ball, replay, and omitted-operator hypotheses. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

set_option autoImplicit false
set_option warningAsError true

/-- Even an exact residual selects a local continuation only when its
candidate belongs to the same ball. -/
theorem zero_residual_outside_first_ball :
    (∃! x : ℝ, x - x ^ 2 = 0 ∧ |x| ≤ 1 / 2) ∧
    ∃ y : ℝ, y - y ^ 2 = 0 ∧ 1 / 2 < |y| := by
  refine ⟨⟨0, by norm_num, ?_⟩, 1, by norm_num⟩
  intro y hy
  have product : y * (1 - y) = 0 := by nlinarith only [hy.1]
  rcases mul_eq_zero.mp product with zero | one
  · exact zero
  have yOne : y = 1 := by linarith only [one]
  rw [yOne] at hy
  norm_num at hy

/-- A single nonzero test vector may have zero omitted flux even though a
perturbation of that vector has a nonzero omitted flux. -/
theorem vanishing_sample_tail_with_nonzero_linear_tail :
    ∃ tail : (ℝ × ℝ) →L[ℝ] ℝ, tail (1, 0) = 0 ∧ tail (1, 1) = 1 := by
  exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, rfl, rfl⟩

/-- One prescribed-load replay has a nonzero nonlinear residual at any
positive duration in this scalar quadratic example. -/
theorem one_replay_nonzero_residual (D : ℝ) (positive : 0 < D) :
    let step := fun x : ℝ => D * (1 - x ^ 2)
    let candidate := step 0
    |candidate - step candidate| = D ^ 3 ∧ 0 < |candidate - step candidate| := by
  have difference : D - D * (1 - D ^ 2) = D ^ 3 := by ring
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, mul_one]
  rw [difference, abs_of_pos (pow_pos positive _)]
  exact ⟨rfl, pow_pos positive _⟩

end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
