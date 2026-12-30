import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRatio

/-! # A finite unconditional bound for the six-prime equation

Every exponent may vanish. The three positive blocks may occur in any
of the three sign patterns. At the prime two the local powers are squares
of odd integers, so the principal units have depth at least three.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixEquation

open SixRatio
open Equation (sign swap)

set_option autoImplicit false

def Solution (a b c d e f : ℕ) : Prop :=
  sign (2 ^ a * 3 ^ b) (5 ^ c * 7 ^ d) (11 ^ e * 13 ^ f)

def height (a b c d e f : ℕ) := max (max (max a b) (max c d)) (max e f)

theorem two : Place 2 3 2 5 7 11 13 := by constructor <;> decide +kernel

theorem three : Place 3 1 2 5 7 11 13 := by constructor <;> decide +kernel

theorem five : Place 5 1 4 2 3 11 13 := by constructor <;> decide +kernel

theorem seven : Place 7 1 6 2 3 11 13 := by constructor <;> decide +kernel

theorem eleven : Place 11 1 10 2 3 5 7 := by constructor <;> decide +kernel

theorem thirteen : Place 13 1 12 2 3 5 7 := by constructor <;> decide +kernel

variable {a b c d e f x y z n : ℕ}

theorem rotate (h : sign x y z) : sign z x y := by
  unfold sign at *
  omega

theorem reduce (h : Solution a b c d e f) (bound : Estimate n) (hn : 2 ≤ n)
    (hm : height a b c d e f ≤ 2 ^ n) : height a b c d e f < 2 ^ (n - 1) := by
  unfold height at hm ⊢
  have h₁ : max (max c d) (max e f) ≤ 2 ^ n := by omega
  have h₂ : max (max a b) (max e f) ≤ 2 ^ n := by omega
  have h₃ : max (max a b) (max c d) ≤ 2 ^ n := by omega
  have ha := at_place bound hn two h (by positivity) (dvd_mul_right (2 ^ a) _) h₁
  have hb := at_place bound hn three h (by positivity) (dvd_mul_left (3 ^ b) _) h₁
  have hc := at_place bound hn five (swap h) (by positivity) (dvd_mul_right (5 ^ c) _) h₂
  have hd := at_place bound hn seven (swap h) (by positivity) (dvd_mul_left (7 ^ d) _) h₂
  have he := at_place bound hn eleven (rotate h) (by positivity) (dvd_mul_right (11 ^ e) _) h₃
  have hf := at_place bound hn thirteen (rotate h) (by positivity) (dvd_mul_left (13 ^ f) _) h₃
  exact max_lt (max_lt (max_lt ha hb) (max_lt hc hd)) (max_lt he hf)

theorem shrink (h : Solution a b c d e f) (hn : 12288 ≤ n)
    (hm : height a b c d e f ≤ 2 ^ n) : height a b c d e f < 2 ^ (n - 1) :=
  reduce h (coarse hn) (by omega) hm

theorem cutoff_of {N : ℕ} (pos : 0 < N) (h : Solution a b c d e f)
    (bound : ∀ n, N + 1 ≤ n → Estimate n) : height a b c d e f < 2 ^ N := by
  let M := height a b c d e f
  by_contra! bad
  have ne : M ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) bad).ne'
  have low : N ≤ M.log2 := le_of_not_gt (fun lt => bad.not_gt ((Nat.log2_lt ne).mp lt))
  have v := reduce h (bound (M.log2 + 1) (by omega)) (by omega) (Nat.lt_log2_self (n := M)).le
  rw [Nat.add_sub_cancel] at v
  exact (Nat.log2_self_le ne).not_gt v

theorem cutoff (h : Solution a b c d e f) : height a b c d e f < 2 ^ 12287 :=
  cutoff_of (by decide) h (fun _ => coarse)

/-- The four-base argument with all hypotheses expanded. -/
theorem all_signs (a b c d e f : ℕ)
    (h : 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e * 13 ^ f ∨
      2 ^ a * 3 ^ b + 11 ^ e * 13 ^ f = 5 ^ c * 7 ^ d ∨
      5 ^ c * 7 ^ d + 11 ^ e * 13 ^ f = 2 ^ a * 3 ^ b) :
    max (max (max a b) (max c d)) (max e f) < 2 ^ 12287 :=
  cutoff h

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixEquation
