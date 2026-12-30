import Navier.ExactRoundCapture.Closest

/-! Exact endpoint tests for signed zero and overflow. Both ties go to the even encoding. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

/-- Halfway between the largest finite value and the next power of two. -/
def overflow : ℝ := 2^53 * spacing 2045 - spacing 2045 / 2

theorem overflow_eq : overflow = (2 : ℝ)^1024 - 2^970 := by
  have eq : spacing 2045 = (2 : ℝ)^971 := by
    change (2 : ℝ)^((971 : ℕ) : ℤ) = _
    rw [zpow_natCast]
  rw [overflow, eq, ← pow_add]
  conv_lhs => rhs; rw [show (971 : ℕ) = 970 + 1 by rfl, pow_succ, mul_div_cancel_right₀ _ (by norm_num)]

def raw (word : U64) : ℕ := word.val % 2^63

theorem raw_eq {word : U64} {neg : Bool} {s n : ℕ} (valid : Valid .binary64 s n)
    (encoding : word.val = bits .binary64 neg s n) :
    raw word = magnitudeBits .binary64 s n := by
  rw [raw, encoding]
  exact bits_magnitude neg valid

private theorem reaches_zero {s n : ℕ} {x : ℝ} (valid : Valid .binary64 s n)
    (pos : 0 ≤ x) (h : Nearest (x / spacing s) n) :
    magnitudeBits .binary64 s n = 0 ↔ 2 * x ≤ spacing 0 := by
  have normal : s = 0 ∨ 2^52 ≤ n := valid.2.2
  have g := spacing_pos s
  obtain ⟨near, even⟩ := h.absolute
  change s * 2^52 + n = 0 ↔ _
  constructor
  · intro zero
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ n = 0 := by omega
    simpa [abs_of_nonneg pos] using near
  · intro tiny
    by_cases empty : n = 0
    · omega
    have left : spacing s ≤ (n : ℝ) * spacing s :=
      le_mul_of_one_le_left g.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr empty)
    have ge := tiny.trans (spacing_mono (Nat.zero_le s))
    have lower := neg_le_abs (x - n * spacing s)
    have parity := even (by linarith)
    have two : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right two g.le]

private theorem reaches_infinity {s n : ℕ} {x : ℝ} (valid : Valid .binary64 s n)
    (high : x < 2^53 * spacing s) (h : Nearest (x / spacing s) n) :
    magnitudeBits .binary64 s n = Format.binary64.infinity ↔ overflow ≤ x := by
  rw [overflow_iff valid]
  change s = 2045 ∧ n = 2^53 ↔ _
  have limit : s ≤ 2045 := valid.1
  have g := spacing_pos 2045
  unfold overflow
  obtain ⟨near, even⟩ := h.absolute
  by_cases last : s = 2045
  · subst s
    constructor
    · rintro ⟨_, rfl⟩
      rw [show (↑(2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num] at near
      linarith [neg_le_abs (x - 2^53 * spacing 2045)]
    intro huge
    have bound : n ≤ 2^53 := valid.2.1
    refine ⟨rfl, ?_⟩
    by_contra ne
    have lt : (n : ℝ) + 1 ≤ 2^53 := by exact_mod_cast (show n + 1 ≤ 2^53 by omega)
    have upper := mul_le_mul_of_nonneg_right lt g.le
    have lower := le_abs_self (x - n * spacing 2045)
    have parity := even (by linarith)
    have less : (n : ℝ) + 2 ≤ 2^53 := by exact_mod_cast (show n + 2 ≤ 2^53 by omega)
    linarith [mul_le_mul_of_nonneg_right less g.le]
  · have upper := spacing_mono (show s + 1 ≤ 2045 by omega)
    rw [spacing_succ] at upper
    exact iff_of_false (fun a => last a.1) (by linarith only [upper, g, high])

structure Range (x : ℝ) (neg : Bool) (word : U64) : Prop where
  sign : Navier.ExactSumCapture.negative word = neg
  bounded : raw word ≤ Format.binary64.infinity
  zero : raw word = 0 ↔ 2 * x ≤ spacing 0
  infinite : raw word = Format.binary64.infinity ↔ overflow ≤ x

private theorem sign_eq {word : U64} {neg : Bool} {s n : ℕ} (valid : Valid .binary64 s n)
    (encoding : word.val = bits .binary64 neg s n) :
    Navier.ExactSumCapture.negative word = neg := by
  have bound : magnitudeBits .binary64 s n < 2^63 := sign_separate valid
  rw [Navier.ExactSumCapture.negative, encoding, bits]
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Format.signBit, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

theorem Rounded.range {x : ℝ} {neg : Bool} {word : U64} (h : Rounded x neg word) :
    Range x neg word := by
  cases h with
  | lattice s n valid pos _ high near encoding =>
    have eq := raw_eq valid encoding
    exact ⟨sign_eq valid encoding, eq.le.trans (magnitude_bound valid),
      by rw [eq]; exact reaches_zero valid pos near,
      by rw [eq]; exact reaches_infinity valid high near⟩
  | beyond huge encoding =>
    have valid : Valid .binary64 2045 (2^53) := ⟨le_rfl, by decide, Or.inr (by decide)⟩
    have eq : raw word = Format.binary64.infinity :=
      (raw_eq valid encoding).trans ((overflow_iff valid).mpr ⟨rfl, by decide⟩)
    have over : overflow ≤ x := by
      rw [overflow_eq]
      exact (sub_le_self _ (by positivity)).trans huge
    have notTiny : ¬2 * x ≤ spacing 0 := by
      have le := spacing_mono (show 0 ≤ 2045 by decide)
      unfold overflow at over
      linarith only [over, le, spacing_pos 2045]
    exact ⟨sign_eq valid encoding, eq.le,
      iff_of_false (by rw [eq]; decide) notTiny, iff_of_true eq over⟩

/-- info: 'Navier.ExactRoundCapture.Rounded.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.range

end
end Navier.ExactRoundCapture
