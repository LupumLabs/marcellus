import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Sharp quadratic rate on large cycles

After division by the squared half-size, the denominator of the trial
rate is the square of `π * sinc (π / m)`. Continuity at zero then gives
the same leading constant as the lower bound.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Filter Topology

/-- Trial rate on a cycle of `2*m` sites. -/
def trialRate (m : ℕ) : ℝ :=
  Real.sqrt (147/32 * (1 + 3 * sin (π/(m:ℝ)))) / sin (π/(m:ℝ))^2

theorem trialRate_pos (m : ℕ) (hm : 3 ≤ m) : 0 < trialRate m := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast show 1 < m by omega
  have mp : (0 : ℝ) < m := zero_lt_one.trans hm'
  have hs := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hm')
  unfold trialRate
  positivity

theorem scaled_sine_limit : Tendsto (fun m : ℕ => sin (π/(m:ℝ)) * (m:ℝ)) atTop (𝓝 π) := by
  have hθ := tendsto_const_div_atTop_nhds_zero_nat π
  have h : Tendsto (fun m : ℕ => sinc (π/(m:ℝ)) * π) atTop (𝓝 π) := by
    simpa using ((continuous_sinc.tendsto 0).comp hθ).mul_const π
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [sinc_of_ne_zero (by positivity), div_div_eq_mul_div, div_mul_cancel₀ _ pi_ne_zero]

theorem trialRate_limit :
    Tendsto (fun m : ℕ => trialRate m / (m:ℝ)^2) atTop (𝓝 (Real.sqrt (147/32) / π^2)) := by
  have hθ := tendsto_const_div_atTop_nhds_zero_nat π
  have hs : Tendsto (fun m : ℕ => sin (π/(m:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sin_zero] using (continuous_sin.tendsto 0).comp hθ
  have hn : Tendsto (fun m : ℕ => Real.sqrt (147/32 * (1 + 3 * sin (π/(m:ℝ)))))
      atTop (𝓝 (Real.sqrt (147/32))) := by
    simpa only [mul_zero, add_zero, mul_one] using (((hs.const_mul 3).const_add 1).const_mul (147/32)).sqrt
  simpa only [trialRate, Pi.div_def, mul_pow, div_div] using
    hn.div (scaled_sine_limit.pow 2) (pow_ne_zero 2 pi_ne_zero)

/-- Every rate sequence between the quadratic lower bound and the trial
rate has the same normalized limit. -/
theorem optimal_rate_limit (a : ℕ → ℝ)
    (hl : ∀ m : ℕ, 3 ≤ m → Real.sqrt (147/32) * (m:ℝ)^2 / π^2 ≤ a m)
    (hu : ∀ m : ℕ, 3 ≤ m → a m ≤ trialRate m) :
    Tendsto (fun m : ℕ => a m / (m:ℝ)^2) atTop (𝓝 (Real.sqrt (147/32) / π^2)) := by
  refine tendsto_const_nhds.squeeze' trialRate_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have mp : 0 < m := by omega
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div]
    exact hl m hm
  · filter_upwards [eventually_ge_atTop 3] with m hm
    exact div_le_div_of_nonneg_right (hu m hm) (sq_nonneg _)

end
end Mhd.Kyp.Hall.Model.Cycle
