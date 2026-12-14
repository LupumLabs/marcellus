import Max.Heat.PrefixExchange
import Mathlib.Data.Nat.Choose.Basic

/-! # Exact transcript counts by an adjacent binomial scan -/

namespace Max.PrefixExchange

set_option autoImplicit false

/-- The new layer consists of strings with exactly t disagreements. -/
theorem ball_succ (k t : ℕ) : ball k (t+1) = ball k t + k.choose t := by
  induction k generalizing t with
  | zero => cases t <;> simp [ball]
  | succ k ih =>
    cases t with
    | zero => simp [ball, ball_zero, ih 0]
    | succ t =>
      simp only [ball, Nat.choose_succ_succ', Nat.add_sub_cancel]
      rw [ih (t+1), ih t]
      omega

theorem ball_full {k t : ℕ} (h : k < t) : ball k t = 2^k := by
  induction k generalizing t with
  | zero => simp [ball, h]
  | succ k ih =>
    rw [ball, ih (by omega), ih (by omega), pow_succ, Nat.mul_two]

private def scan (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | left+1, i, coeff, total =>
    scan k left (i+1) (coeff * (k-i) / (i+1)) (total+coeff)

private theorem scan_eq (k left i : ℕ) :
    scan k left i (k.choose i) (ball k i) = ball k (i+left) := by
  induction left generalizing i with
  | zero => rfl
  | succ left ih =>
    rw [scan, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega),
      ← ball_succ, ih, show i+1+left = i+(left+1) by omega]

/-- At most k successive coefficient updates. A weight above k
admits every transcript and bypasses the scan. -/
def fastBall (k t : ℕ) : ℕ :=
  if k < t then 2^k else scan k t 0 1 0

theorem fastBall_eq (k t : ℕ) : fastBall k t = ball k t := by
  unfold fastBall
  split
  · exact (ball_full ‹_›).symm
  simpa only [Nat.choose_zero_right, ball_zero, zero_add] using scan_eq k t 0

theorem fastBall_zero (k : ℕ) : fastBall k 0 = 0 := by
  rw [fastBall_eq, ball_zero]

theorem fastBall_one (k : ℕ) : fastBall k 1 = 1 := by
  rw [fastBall_eq, ball_succ k 0, ball_zero, Nat.choose_zero_right, zero_add]

theorem fastBall_full {k t : ℕ} (h : k < t) : fastBall k t = 2^k := by
  rw [fastBall, if_pos h]

end Max.PrefixExchange
