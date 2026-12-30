import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightFloor

/-! # Number of precision doublings

For integer entries bounded by 2^(2^s), use h = 2^(s+n) in the
coefficient estimate. The barrier needs at most 2^(s+100n²) bits.
The additive overhead in the number of doublings is uniform in s.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBudget

open Height HeightFloor

set_option autoImplicit false

variable {n s : ℕ}

theorem labels (n s : ℕ) : n ≤ 2 ^ (s + n) :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem width (hn : 0 < n) :
    Quadratic.width (n + 4) 24 ^ 2 ≤ 2 ^ ((n + 8) * (n + 4) * 2) := by
  have base : (n + 4 + 1) * 24 + 1 ≤ 2 ^ (n + 8) := by
    have h : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    rw [pow_add]
    omega
  rw [pow_mul, pow_mul, Quadratic.width]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left base _) _

theorem cost (hn : 0 < n) (s : ℕ) :
    2 * (bits n (2 ^ (s + n)) + 7) + 17 ≤ 2 ^ (s + 100 * n ^ 2) := by
  let h := 2 ^ (s + n)
  let w := Quadratic.width (n + 4) 24 ^ 2
  have hp : 0 < h := by unfold h; positivity
  have wp : 0 < w := by unfold w Quadratic.width; positivity
  have b : 2 * ((128 * h + 3) * w + 7) + 17 ≤ 2 ^ 9 * h * w := by
    have wh : w ≤ h * w := Nat.le_mul_of_pos_left _ hp
    linarith only [wh, wp]
  refine b.trans ((Nat.mul_le_mul_left (2 ^ 9 * h) (width hn)).trans ?_)
  unfold h
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]

theorem floor (hn : 0 < n) (s : ℕ) :
    ((2 : ℝ) ^ (2 ^ (s + 100 * n ^ 2) : ℕ))⁻¹ ≤
      ((2 : ℝ) ^ (2 * (bits n (2 ^ (s + n)) + 7) + 17))⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (cost hn s))

end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBudget
