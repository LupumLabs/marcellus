import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Operator.Mul
import Max.Remeshing.RemeshingStoppedGraph

/-! # Terminal rotation control

The point `1` lies in the complex unit disk, a closed convex cap. Every exact
rotation suffix from `1` stays in the cap. Its forward Euler image is outside
the cap at every positive step size, even though the Euler approximation has
a quadratic local remainder.
-/

namespace Max.RemeshingStoppedGraph.Controls

set_option autoImplicit false

open Metric
open scoped NNReal

/-- The exact unit-speed rotation group restricted to nonnegative times. -/
noncomputable def rotation : FlowFamily Unit ℂ where
  step _ t := ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((t : ℝ) * Complex.I))
  step_zero _ z := by simp
  step_add _ s t z := by
    simp only [NNReal.coe_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      ContinuousLinearMap.mul_apply']
    ac_rfl
  nonexpansive _ t := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [ContinuousLinearMap.mul_apply', dist_eq_norm, ← mul_sub, norm_mul,
      Complex.norm_exp_ofReal_mul_I, NNReal.coe_one, one_mul, le_refl]

private theorem rotation_word_mem_disk (w : List (Unit × ℝ≥0)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : rotation.word w z ∈ closedBall (0 : ℂ) 1 := by
  induction w generalizing z with
  | nil => exact hz
  | cons b w ih =>
    apply ih
    simpa [mem_closedBall, dist_zero_right, rotation, norm_mul, Complex.norm_exp_ofReal_mul_I]
      using hz

/-- Every exact suffix from the boundary point passes the cap. -/
theorem terminal_suffix_mem_disk (w : List (Unit × ℝ≥0)) :
    rotation.word w 1 ∈ closedBall (0 : ℂ) 1 := by
  apply rotation_word_mem_disk
  simp [mem_closedBall, dist_zero_right]

/-- The distance between the exact and Euler images at the terminal is at most `h²`. -/
theorem terminal_euler_remainder (h : ℝ≥0) (hh : h ≤ 1) :
    dist (rotation.step () h 1) (1 + (h : ℝ) • Complex.I) ≤ (h : ℝ) ^ 2 := by
  have hnorm : ‖((h : ℝ) : ℂ) * Complex.I‖ = (h : ℝ) := by
    simp [abs_of_nonneg h.coe_nonneg]
  have hsmall : ‖((h : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
    rw [hnorm]
    exact_mod_cast hh
  simpa [rotation, dist_eq_norm, Complex.real_smul, sub_add_eq_sub_sub, hnorm] using
    Complex.norm_exp_sub_one_sub_id_le hsmall

/-- Every positive Euler step at the terminal leaves the closed convex cap. -/
theorem terminal_euler_notMem_disk {h : ℝ} (hh : 0 < h) :
    1 + h • Complex.I ∉ closedBall (0 : ℂ) 1 := by
  intro hmem
  have hnorm : ‖1 + h • Complex.I‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hmem
  have hsquare : ‖1 + h • Complex.I‖ ^ 2 = 1 + h ^ 2 := by
    rw [Complex.real_smul, Complex.sq_norm]
    simpa only [Complex.ofReal_one, one_pow] using Complex.normSq_add_mul_I 1 h
  have hle := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hsquare, one_pow] at hle
  linarith [sq_pos_of_pos hh]

end Max.RemeshingStoppedGraph.Controls

/-- info: 'Max.RemeshingStoppedGraph.Controls.terminal_suffix_mem_disk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingStoppedGraph.Controls.terminal_suffix_mem_disk

/-- info: 'Max.RemeshingStoppedGraph.Controls.terminal_euler_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingStoppedGraph.Controls.terminal_euler_remainder

/-- info: 'Max.RemeshingStoppedGraph.Controls.terminal_euler_notMem_disk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingStoppedGraph.Controls.terminal_euler_notMem_disk
