import Max.Hypotheses.PolyMax.Bidegree.Truncated.Window
import Mathlib.Tactic.Linarith

/-! # Cost of the extra spatial degrees

Each increment in the spatial slack adds a quadratic boundary layer.
The extra layer is charged only while the other degree is scarce.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

set_option autoImplicit false

private theorem binary_succ (m w i h : ℕ) :
    binaryWith (w+1) m (i+1) h = binaryWith w m (i+1) h + (m+w).choose i * 2^m := by
  have le := Nat.choose_le_choose (i+1) (show m ≤ m+w by omega)
  unfold binaryWith
  rw [← Nat.add_assoc m w 1, Nat.choose_succ_succ', Nat.add_sub_assoc le, add_mul]
  omega

private theorem layer (m w h : ℕ) :
    cutWith (w+1) m h = cutWith w m h +
      2 * (9 + 27*(m+w) + 27*(m+w).choose 2) * 2^m := by
  have same : binaryWith (w+1) m 0 h = binaryWith w m 0 h := by simp [binaryWith]
  simp only [cutWith, Finset.sum_range_succ, Finset.sum_range_zero,
    binary_succ m w 0, binary_succ m w 1, binary_succ m w 2, same,
    Nat.choose_zero_right, Nat.choose_one_right,
    show Nat.choose 3 2 = 3 by decide, show Nat.choose 3 3 = 1 by decide]
  ring

private theorem layer_le (z : ℕ) :
    2 * (9 + 27*z + 27*z.choose 2) ≤ 27*(z+1)^2 := by
  rw [Nat.choose_two_right]
  have le : 2 * (z * (z-1) / 2) ≤ z^2 :=
    (Nat.mul_div_le _ _).trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  linarith

private theorem spend (m s h : ℕ) :
    cutWith (7+s) m h ≤ cut m h + s * 27 * (m+7+s)^2 * 2^m := by
  induction s with
  | zero =>
    rw [Nat.add_zero, zero_mul, zero_mul, zero_mul, Nat.add_zero]
    exact le_rfl
  | succ s ih =>
    rw [← Nat.add_assoc, layer, ← Nat.add_assoc, ← Nat.add_assoc]
    refine (Nat.add_le_add ih (Nat.mul_le_mul_right _ (layer_le _))).trans ?_
    have le := Nat.pow_le_pow_left (Nat.le_succ (m+7+s)) 2
    linarith only [Nat.mul_le_mul_left (s * 27 * 2^m) le]

/-- The spatial increment, including the norm row, costs at most
243 k (m+1)² times the full binary expansion. -/
theorem spatial_cost (m k h : ℕ) :
    cutWith (7 + slack m k) m h ≤ cut m h + 243*k*(m+1)^2*2^m := by
  refine (spend m (slack m k) h).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  unfold slack
  split
  · rename_i le
    have sq := Nat.pow_le_pow_left (show 2*(m+7+4*k) ≤ 3*(m+1) by omega) 2
    linarith only [Nat.mul_le_mul_left (27*k) sq]
  · simp

end Max.Hypotheses.PolyMax.Bidegree.Truncated
