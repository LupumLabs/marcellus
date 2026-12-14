import Navier.Semantics.RadauHistoryContraction.ErrorPropagation

/-! Compare the accepted history with the reference sampled at the same clock. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

def sampledHistory (A : Port L P) (B : Port R P) (ref : ℝ → L × R) (h t : ℝ) :
    CoupledHistory L R P :=
  ⟨ref t, observation A B (ref t - ref (t - h)),
    observation A B (ref (t - h) - ref (t - 2 * h))⟩

def quadraticState (A : Port L P) (B : Port R P) (x : L × R) (t : ℝ) : L × R :=
  x + t • generator A B x + (t ^ 2 / 2) • generator A B (generator A B x)

theorem quadraticState_observation (A : Port L P) (B : Port R P) (x : L × R) (t : ℝ) :
    observation A B (quadraticState A B x t) = taylorSample A B x t := by
  simp only [quadraticState, taylorSample, map_add, map_smul]

theorem startup_sampled_bound (A : Port L P) (B : Port R P) (ref : ℝ → L × R)
    (h M : ℝ) (hh : 0 ≤ h) (hM : 0 ≤ M) (x : L × R) (initial : ref 0 = x)
    (first : ‖ref (-h) - quadraticState A B x (-h)‖ ≤ (91 / 20) * M * h ^ 3)
    (second : ‖ref (-2 * h) - quadraticState A B x (-2 * h)‖ ≤ 8 * (91 / 20) * M * h ^ 3) :
    ((startupHistory A B h x).difference (sampledHistory A B ref h 0)).weightedNorm ≤
      328 * M * h ^ 3 := by
  let err := (startupHistory A B h x).difference (sampledHistory A B ref h 0)
  let d := ref (-h) - quadraticState A B x (-h)
  let e := ref (-2 * h) - quadraticState A B x (-2 * h)
  have state : err.state = 0 := by simp [err, History.difference, startupHistory, sampledHistory, initial]
  have recent : err.recent = observation A B d := by
    simp only [err, History.difference, startupHistory, sampledHistory, initial, zero_sub,
      ← quadraticState_observation, d, map_sub]
    abel
  have older : err.older = observation A B (e - d) := by
    simp only [err, History.difference, startupHistory, sampledHistory, zero_sub,
      ← quadraticState_observation, d, e, map_sub]
    rw [show -(2 * h) = -2 * h by ring]
    abel
  have hcap : 0 ≤ M * h ^ 3 := by positivity
  change max ‖err.state‖ (max (16 * ‖err.recent‖) (8 * ‖err.older‖)) ≤ _
  rw [state, norm_zero, recent, older]
  refine max_le (by positivity) (max_le ?_ ?_)
  · have bound := (observation_le A B d).trans first
    nlinarith only [bound, hcap]
  · have bound := (observation_le A B (e - d)).trans
      ((norm_sub_le e d).trans (add_le_add second first))
    nlinarith only [bound, hcap]

/-- Only the endpoint defect and its observed difference enter this comparison.
The older difference shifts from the same two reference samples. -/
theorem sampled_step_defect (A : Port L P) (B : Port R P) (ref : ℝ → L × R)
    (h t : ℝ) :
    ((macroStep A B h (sampledHistory A B ref h t)).difference
      (sampledHistory A B ref h (t + h))).weightedNorm ≤
      16 * ‖macroEndpoint A B h (sampledHistory A B ref h t) - ref (t + h)‖ := by
  let delta := macroEndpoint A B h (sampledHistory A B ref h t) - ref (t + h)
  let err := (macroStep A B h (sampledHistory A B ref h t)).difference
    (sampledHistory A B ref h (t + h))
  have recent : err.recent = observation A B delta := by
    simp only [err, History.difference, macroStep, shift, sampledHistory,
      add_sub_cancel_right, delta, map_sub]
    abel
  have older : err.older = 0 := by
    simp only [err, History.difference, macroStep, shift, sampledHistory, add_sub_cancel_right]
    rw [show t + h - 2 * h = t - h by ring, sub_self]
  change max ‖delta‖ (max (16 * ‖err.recent‖) (8 * ‖err.older‖)) ≤ _
  rw [recent, older, norm_zero, mul_zero]
  refine max_le (by linarith [norm_nonneg delta])
    (max_le (mul_le_mul_of_nonneg_left (observation_le A B delta) (by norm_num))
      (by positivity))

private theorem scale_exp (h : ℝ) (n : ℕ) :
    Real.exp (-(n : ℝ) * h) = Real.exp (-h) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem sampled_trajectory_error (A : Port L P) (B : Port R P) (ref : ℝ → L × R)
    (h M : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (hM : 0 ≤ M) (x : L × R)
    (initial : ((startupHistory A B h x).difference
      (sampledHistory A B ref h 0)).weightedNorm ≤ 328 * M * h ^ 3)
    (defect : ∀ k : ℕ, ‖macroEndpoint A B h (sampledHistory A B ref h ((k : ℝ) * h)) -
      ref ((k : ℝ) * h + h)‖ ≤ 56 * M * Real.exp (-(k : ℝ) * h) * h ^ 4) (n : ℕ) :
    ((numericalHistory A B h x n).difference
      (sampledHistory A B ref h ((n : ℝ) * h))).weightedNorm ≤
      2150 * M * h ^ 3 * (1 - h / 2) ^ n := by
  let e (k : ℕ) := ((numericalHistory A B h x k).difference
    (sampledHistory A B ref h ((k : ℝ) * h))).weightedNorm
  apply decaying_defect_bound e hh hs hM _ _ n
  · simpa only [e, numericalHistory, Function.iterate_zero_apply, Nat.cast_zero, zero_mul] using initial
  · intro k
    let t := (k : ℝ) * h
    let Y := numericalHistory A B h x k
    let Z := sampledHistory A B ref h t
    simp only [e, numericalHistory_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    change ((macroStep A B h Y).difference (sampledHistory A B ref h (t + h))).weightedNorm ≤
      (1 - h / 2) * (Y.difference Z).weightedNorm + _
    have contraction := macroStep_difference_bound A B hh (hs.trans (by norm_num)) Y Z
    have localErr := mul_le_mul_of_nonneg_left (defect k) (by norm_num : (0 : ℝ) ≤ 16)
    have injection := (sampled_step_defect A B ref h t).trans localErr
    rw [scale_exp h k] at injection
    calc
      _ ≤ ((macroStep A B h Y).difference (macroStep A B h Z)).weightedNorm +
          ((macroStep A B h Z).difference (sampledHistory A B ref h (t + h))).weightedNorm :=
        difference_triangle _ _ _
      _ ≤ _ := by linarith only [contraction, injection]

end

end Navier.Semantics.RadauHistoryContraction
