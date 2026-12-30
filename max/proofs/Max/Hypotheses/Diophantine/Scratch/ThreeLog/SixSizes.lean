import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSchedule

/-! # Projection sizes for the common schedule

The same cube side meets all three cardinal thresholds. In additive
dimension two the more precise projection theorem bounds the exceptional
relation height by H L² instead of the cubic threshold for dimension three.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSizes

open SixSchedule

set_option autoImplicit false

variable {n H a : ℕ}

theorem degree (n H : ℕ) : D n H ≤ H ^ 4 * L n ^ 8 := by
  refine (Nat.mul_le_mul_left _ (Nat.sub_le (K n H) 1)).trans_eq ?_
  unfold K
  ring

theorem square (hn : 16 ≤ n) (hh : 0 < H) : D n H < q n H ^ 2 := by
  have := Lpos hn
  refine (degree n H).trans_lt ?_
  rw [show q n H ^ 2 = H ^ 4 * L n ^ 8 * (4 * (H ^ 2 * L n ^ 4)) by unfold q; ring]
  apply lt_mul_of_one_lt_right (by positivity)
  have lo : 0 < H ^ 2 * L n ^ 4 := by positivity
  omega

theorem cube (hn : 16 ≤ n) (hh : 0 < H) : D n H ^ 2 < q n H ^ 3 := by
  have := Lpos hn
  refine (Nat.pow_le_pow_left (degree n H) 2).trans_lt ?_
  rw [show q n H ^ 3 = (H ^ 4 * L n ^ 8) ^ 2 * (8 * (H * L n ^ 2)) by unfold q; ring]
  apply lt_mul_of_one_lt_right (by positivity)
  have lo : 0 < H * L n ^ 2 := by positivity
  omega

theorem fourth (hn : 16 ≤ n) (hh : 0 < H) : D n H ^ 3 < q n H ^ 4 := by
  have := Lpos hn
  refine (Nat.pow_le_pow_left (degree n H) 3).trans_lt ?_
  rw [show q n H ^ 4 = (H ^ 4 * L n ^ 8) ^ 3 * 16 by unfold q; ring]
  exact lt_mul_of_one_lt_right (by positivity) (by decide)

theorem short (hn : 16 ≤ n) (hh : 0 < H) (le : a * q n H ≤ D n H) : a ≤ H * L n ^ 2 := by
  apply Nat.le_of_mul_le_mul_right _ (qpos hn hh)
  refine (le.trans (degree n H)).trans ?_
  rw [show H * L n ^ 2 * q n H = 2 * (H ^ 4 * L n ^ 8) by unfold q; ring]
  omega

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSizes
