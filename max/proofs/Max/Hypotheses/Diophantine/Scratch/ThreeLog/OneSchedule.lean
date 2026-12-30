import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneEnvelope
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.LogBounds

/-! # A fixed two-logarithm schedule

Use L = 20 n, a uniform choice attaining the same quartic ceiling as the
variable schedule. The proof needs only n ≥ 20 and log(2 B) ≤ n. The exact
identity q² = K L is preserved. No auxiliary logarithmic ceiling enters.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSchedule

open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

def level (n : ℕ) : ℕ := 20 * n

def height (n : ℕ) : ℕ := 2000000 * n

def order (n : ℕ) : ℕ := 100 * height n ^ 2 * level n

def side (n : ℕ) : ℕ := 10 * height n * level n

def bound (n : ℕ) : ℕ := side n + level n

def count (n : ℕ) : ℕ := order n * level n

def cutoff (s n : ℕ) : ℕ := s * (count n - 1)

variable {n B : ℕ}

theorem square (n : ℕ) : side n * side n = count n := by
  unfold count side order
  ring

theorem quartic (n : ℕ) : count n = 160000000000000000 * n ^ 4 := by
  unfold count order height level
  ring

theorem level_pos (hn : 20 ≤ n) : 0 < level n := by unfold level; omega

theorem height_pos (hn : 20 ≤ n) : 0 < height n := by unfold height; omega

theorem order_large (hn : 20 ≤ n) : 100 ≤ order n := by
  have h : 0 < height n ^ 2 * level n := Nat.mul_pos (Nat.pow_pos (height_pos hn)) (level_pos hn)
  rw [order, mul_assoc]
  exact Nat.le_mul_of_pos_right _ h

theorem count_pos (hn : 20 ≤ n) : 0 < count n :=
  Nat.mul_pos (lt_of_lt_of_le (by decide) (order_large hn)) (level_pos hn)

theorem size (hn : 20 ≤ n) : level n * (order n - 1) < side n * side n := by
  rw [square, count, mul_comm (order n)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (lt_of_lt_of_le (by decide) (order_large hn))
    (by decide)) (level_pos hn)

theorem box (n : ℕ) : bound n ≤ 10 ^ 9 * n ^ 2 := by
  unfold bound side height level
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]

theorem cost (hn : 20 ≤ n) : 8 * (bound n * height n) ≤ order n := by
  have h : 0 < height n := height_pos hn
  have g := Nat.le_mul_of_pos_left (height n) h
  have e := Nat.mul_le_mul_right (level n) g
  unfold order bound side
  linarith only [e, Nat.zero_le (height n * level n)]

theorem small_cost (hn : 20 ≤ n) :
    2 * (side n * height n) ≤ count n - 1 := by
  have h := cost hn
  have e : side n ≤ bound n := Nat.le_add_right _ _
  have g : order n ≤ count n := Nat.le_mul_of_pos_right _ (level_pos hn)
  have := order_large hn
  have := Nat.mul_le_mul_right (height n) e
  omega

theorem count_log (S : RealLogSpec) (hn : 20 ≤ n) :
    S.L (count n) ≤ 10 * n := by
  have h : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have e := S.monoOn_pos (Nat.cast_pos.mpr (count_pos hn)) (y := 10 ^ 18 * (n : ℝ) ^ 4)
    (by rw [quartic]; push_cast; gcongr; norm_num)
  rw [S.map_mul (by norm_num) (pow_pos hn' 4), S.map_pow (by norm_num), S.map_pow hn'] at e
  norm_num at e
  linarith [LogBounds.ten S, S.le_sub_one hn']

theorem bound_log (S : RealLogSpec) (hn : 20 ≤ n) (hb : 0 < B)
    (ceil : S.L (2 * B) ≤ n) :
    S.L ↑(2 * B * bound n : ℕ) ≤ 5 * n := by
  have h : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hq : 0 < bound n := Nat.lt_of_lt_of_le (level_pos hn) (Nat.le_add_left _ _)
  have e := S.monoOn_pos (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr (box n))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, S.map_mul (by norm_num) (pow_pos hn' 2),
    S.map_pow (by norm_num), S.map_pow hn'] at e
  rw [Nat.cast_mul, Nat.cast_mul, S.map_mul (by positivity) (Nat.cast_pos.mpr hq)]
  norm_num at e ⊢
  linarith [LogBounds.ten S, S.le_sub_one hn']

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSchedule
