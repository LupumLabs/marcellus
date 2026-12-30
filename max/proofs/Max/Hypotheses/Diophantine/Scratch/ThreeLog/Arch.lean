import Max.Hypotheses.Diophantine.Scratch.ThreeLog.LocalCaps

/-! # Archimedean transfer to the fifth exponent

The integer comparisons 24^2 < 11^3 and 35^2 < 11^3 give a coefficient
of 36 times 10^16 for each block. One further unit of 10^16 covers the
factor of two in the sum for every M at least two.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Arch

open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {a b c d e M r : ℕ} {x y z t K : ℝ}

theorem positive (S : RealLogSpec) (h : 1 < x) : 0 < S.L x := by
  simpa only [S.map_one] using S.strictMonoOn_pos zero_lt_one h

theorem block (S : RealLogSpec) (hx : 1 < x) (hy : 1 < y) (ht : 0 < t)
    (compare : (x ^ r * y) ^ 2 < 11 ^ 3)
    (ha : (a : ℝ) ≤ 24 * 10 ^ 16 * r * t) (hb : (b : ℝ) ≤ 24 * 10 ^ 16 * t) :
    S.L (x ^ a * y ^ b) < 36 * 10 ^ 16 * t * S.L 11 := by
  have px := zero_lt_one.trans hx
  have py := zero_lt_one.trans hy
  have h := S.strictMonoOn_pos (by positivity) compare
  rw [S.map_pow (by positivity), S.map_pow (by norm_num), S.map_mul (by positivity) py,
    S.map_pow px] at h
  push_cast at h
  rw [S.map_mul (by positivity) (by positivity), S.map_pow px, S.map_pow py]
  linarith only [mul_le_mul_of_nonneg_right ha (positive S hx).le,
    mul_le_mul_of_nonneg_right hb (positive S hy).le, mul_lt_mul_of_pos_right h ht]

theorem sum (S : RealLogSpec) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (arch : z ≤ x + y) (u : S.L x < K) (v : S.L y < K) : S.L z < S.L 2 + K := by
  rcases le_total x y with h | h
  · have e := S.monoOn_pos hz (by linarith : z ≤ 2 * y)
    rw [S.map_mul (by norm_num) hy] at e
    exact e.trans_lt (by linarith)
  have e := S.monoOn_pos hz (by linarith : z ≤ 2 * x)
  rw [S.map_mul (by norm_num) hx] at e
  exact e.trans_lt (by linarith)

theorem extra (S : RealLogSpec) (hm : 2 ≤ M) : S.L 2 < 10 ^ 16 * S.L M ^ 4 * S.L 11 := by
  have lo := pow_lt_pow_left₀ (Outer.log_lower S hm) (by norm_num) (by decide : 4 ≠ 0)
  refine (S.strictMonoOn_pos (by norm_num) (by norm_num : (2 : ℝ) < 11)).trans ?_
  exact lt_mul_of_one_lt_left (positive S (by norm_num)) (by linarith)

theorem fifth (S : RealLogSpec) (hm : 2 ≤ M)
    (arch : 11 ^ e ≤ 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d)
    (ha : (a : ℝ) ≤ 7 * 10 ^ 17 * S.L M ^ 4) (hb : (b : ℝ) ≤ 24 * 10 ^ 16 * S.L M ^ 4)
    (hc : (c : ℝ) ≤ 24 * 10 ^ 16 * S.L M ^ 4) (hd : (d : ℝ) ≤ 24 * 10 ^ 16 * S.L M ^ 4) :
    (e : ℝ) < 37 * 10 ^ 16 * S.L M ^ 4 := by
  have ht : 0 < S.L M ^ 4 := pow_pos (lt_trans (by norm_num) (Outer.log_lower S hm)) _
  have u := block S (x := 2) (y := 3) (r := 3) (a := a) (by norm_num) (by norm_num)
    ht (by norm_num) (by push_cast; linarith) hb
  have v := block S (x := 5) (y := 7) (r := 1) (a := c) (by norm_num) (by norm_num)
    ht (by norm_num) (by simpa using hc) hd
  have h := sum S (z := 11 ^ e) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast arch) u v
  rw [S.map_pow (by norm_num)] at h
  apply lt_of_mul_lt_mul_right _ (positive S (by norm_num : (1 : ℝ) < 11)).le
  linarith only [h, extra S hm]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Arch
