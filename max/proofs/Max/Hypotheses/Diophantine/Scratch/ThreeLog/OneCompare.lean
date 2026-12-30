import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSchedule
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lower

/-! # A strict determinant gap for the two-log schedule

Use twice the logarithmic upper bound so the lower bound needs only
log p > 1/2. The argument is valid even for s = 1 at the prime two.
The degree sums and all numerical margins are checked first over naturals.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneCompare

open OneGrid OneGrade OneSchedule OneUnit OneProject
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {K L n p s w B : ℕ} {b : Pair} {α β : ℚ}

theorem twice_le (K : ℕ) : 2 * triangle K ≤ K * K := by
  rw [twice]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem scalar {C : ℕ} (hn : 20 ≤ n) (hk : 100 ≤ K) (hc : 8 * C ≤ K) :
    2 * (20 * n + K * (5 * n) + level n * C) < K * (level n - 1) := by
  rw [level, Nat.mul_sub_left_distrib]
  have h₁ := Nat.mul_le_mul_right n hc
  have h₂ := Nat.mul_le_mul_right n hk
  have h₃ := Nat.le_mul_of_pos_right K (by omega : 0 < n)
  have h : 2 * (20 * n + K * (5 * n) + 20 * n * C) + K * 1 < K * (20 * n) := by
    linarith only [h₁, h₂, h₃, hn]
  omega

theorem margin (hn : 20 ≤ n) :
    let K := order n
    let L := level n
    2 * (count n * (10 * n) + (L * triangle K * (5 * n) +
      K * triangle L * (bound n * height n))) < OnePadic.gain K L := by
  intro K L
  let C := bound n * height n
  have h₁ := Nat.mul_le_mul_right (L * (5 * n)) (twice_le K)
  have h₂ := Nat.mul_le_mul_right (K * C) (twice_le L)
  calc
    _ ≤ K * L * (20 * n + K * (5 * n) + L * C) := by
      change 2 * (K * L * (10 * n) + (L * triangle K * (5 * n) + K * triangle L * C)) ≤ _
      linarith only [h₁, h₂]
    _ < _ := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2)
      rw [OnePadic.twice_gain, mul_left_comm, mul_assoc (K * L)]
      exact Nat.mul_lt_mul_of_pos_left (scalar hn (order_large hn) (cost hn)) (count_pos hn)

theorem lower (S : RealLogSpec) (hp : 2 ≤ p) (hs : 0 < s) {d : ℤ}
    (hd : d ≠ 0) (h : (p : ℤ) ^ (s * w) ∣ d) : (w : ℝ) ≤ 2 * S.L d.natAbs := by
  have pos : 0 < p := by omega
  have he := S.monoOn_pos (Nat.cast_pos.mpr (Nat.pow_pos pos : 0 < p ^ (s * w)))
    (Nat.cast_le.mpr (Lower.size hd h))
  rw [Nat.cast_pow, S.map_pow (Nat.cast_pos.mpr pos), Nat.cast_mul] at he
  have h₁ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h₃ := S.monoOn_pos (by norm_num) h₁
  have h₄ : 1 ≤ 2 * (s : ℝ) * S.L p := by nlinarith [S.log_two_bounds.1]
  linarith only [he, mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg w)]

theorem upper (S : RealLogSpec) (hn : 20 ≤ n) (hb : 0 < B) (ceil : S.L (2 * B) ≤ n)
    (h : OneGrid.norm b ≤ B) (height_le : ratHeight S α + ratHeight S β ≤ height n)
    {e : Selection (order n) (level n) (side n)} (he : (OneClear.matrix b α β e).det ≠ 0) :
    2 * S.L (OneClear.matrix b α β e).det.natAbs < OnePadic.gain (order n) (level n) := by
  have hk : 0 < order n := lt_of_lt_of_le (by decide) (order_large hn)
  have hu := OneEnvelope.logarithm S hb hk (level_pos hn) h he
  have h₁ := mul_le_mul_of_nonneg_left (count_log S hn) (Nat.cast_nonneg (count n))
  have h₂ := mul_le_mul_of_nonneg_left (bound_log S hn hb ceil)
    (Nat.cast_nonneg (level n * triangle (order n)))
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left height_le (Nat.cast_nonneg (bound n)))
    (Nat.cast_nonneg (order n * triangle (level n)))
  have e' := hu.trans (add_le_add h₁ (add_le_add h₂ h₃))
  refine (mul_le_mul_of_nonneg_left e' (by norm_num : (0 : ℝ) ≤ 2)).trans_lt ?_
  exact_mod_cast margin hn

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneCompare
