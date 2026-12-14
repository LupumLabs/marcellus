import Max.Arithmetic.CubeProjectionAndThreeLogSchedule

/-! The quartic exponent bound fits the U256 reduction ceiling. -/

namespace Max.Arithmetic.FivePrimeU256Cutoff

open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false

/-- The conditional cutoff. The quartic exponent bound is the analytic input
to this theorem. The elementary logarithm bounds suffice for the entire tail. -/
theorem cutoff_of_quartic_bound (S : RealLogSpec) (M : ℕ)
    (hbound : 2 ≤ M → (M : ℝ) < (7 * 10 ^ 17 : ℝ) * (S.L M) ^ 4) :
    M < 10 ^ 25 := by
  by_contra! hM
  let T : ℝ := 10 ^ 25
  have hT : 0 < T := by norm_num [T]
  have hTM : T ≤ (M : ℝ) := by
    dsimp [T]
    exact_mod_cast hM
  have hlog2 := S.log_two_bounds
  have hlog6 := S.map_pow (x := 2) (by norm_num) 6
  have hlog84 := S.map_pow (x := 2) (by norm_num) 84
  norm_num at hlog6 hlog84
  have hLT : 4 < S.L T := by
    have h := S.monoOn_pos (show (0 : ℝ) < 64 by norm_num) (show 64 ≤ T by norm_num [T])
    linarith
  have hLT_upper : S.L T < (84 * (72 / 100) : ℝ) := by
    have h := S.strictMonoOn_pos hT (show T < (2 : ℝ) ^ 84 by norm_num [T])
    norm_num at h
    linarith
  have hLT_pos : 0 < S.L T := by linarith
  have hbarrier : (7 * 10 ^ 17 : ℝ) < T / (S.L T) ^ 4 := by
    rw [lt_div_iff₀ (pow_pos hLT_pos _)]
    have hp := pow_lt_pow_left₀ hLT_upper hLT_pos.le (by decide : 4 ≠ 0)
    exact (mul_lt_mul_of_pos_left hp (by norm_num)).trans (by norm_num [T])
  have htail : T / (S.L T) ^ 4 ≤ (M : ℝ) / (S.L M) ^ 4 := by
    rcases hTM.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (S.div_log_pow4_strictMono hT hLT hlt).le
  have hLM : 0 < S.L M := lt_of_lt_of_le hLT_pos (S.monoOn_pos hT hTM)
  have hsmall : (M : ℝ) / (S.L M) ^ 4 < (7 * 10 ^ 17 : ℝ) := by
    rw [div_lt_iff₀ (pow_pos hLM _)]
    exact hbound (le_trans (by decide : 2 ≤ 10 ^ 25) hM)
  exact lt_irrefl _ (hbarrier.trans_le htail |>.trans hsmall)

end Max.Arithmetic.FivePrimeU256Cutoff
