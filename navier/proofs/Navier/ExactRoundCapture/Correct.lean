import Navier.ExactRoundCapture.Convert
import Navier.ExactRoundCapture.Range

/-! Nearest-even over all finite signed binary64 words, with exact overflow and zero thresholds. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (negative realValue)
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.FiniteDecoding (decoded_word)

def signedBy (neg : Bool) (x : ℝ) : ℝ := if neg then -x else x

/-- Absolute bound for subnormals and relative bound for normals. -/
def errorBound (x : ℝ) : ℝ := max (spacing 0 / 2) (|x| / 2^53)

/-- Sign includes signed zero. The distance comparison uses real values
only when the output is finite. -/
structure Correct (exact : ℝ) (neg : Bool) (word : U64) : Prop extends Range |exact| neg word where
  finite : Word.exponent word < 2047 ↔ |exact| < overflow
  nearest : Word.exponent word < 2047 → ∀ other : U64, Word.exponent other < 2047 →
    Preferred exact (realValue word) (realValue other) word.val
  error : Word.exponent word < 2047 → |realValue word - exact| ≤ errorBound exact

theorem finite_iff (word : U64) :
    Word.exponent word < 2047 ↔ raw word < Format.binary64.infinity := by
  have field : raw word / 2^52 = Word.exponent word := by
    rw [raw, show (2 : ℕ)^63 = 2^52 * 2^11 by decide, Nat.mod_mul_right_div_self]
    rfl
  rw [← field]
  exact Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)

theorem value_eq (word : U64) :
    realValue word = signedBy (negative word) (↑(Word.magnitude word) * spacing 0) := by
  have unit : spacing 0 = ((2 : ℝ)^1074)⁻¹ := by
    rw [spacing, Nat.cast_zero, zero_sub, zpow_neg, ← zpow_natCast (2 : ℝ) 1074]
    rfl
  simp only [realValue, Navier.SourceProofs.Arithmetic.TripleRow.rationalWord,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [div_eq_mul_inv, unit,
    Navier.SourceProofs.Arithmetic.Signed.signedWord, signedBy, negative, decide_eq_true_eq]
  split_ifs <;> simp_all

private theorem lattice_value {word : U64} {s n : ℕ}
    (eq : Word.magnitude word = n * 2^s) :
    realValue word = signedBy (negative word) (n * spacing s) := by
  rw [value_eq, eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    spacing_mul 0 s (Nat.zero_le _), Nat.sub_zero, mul_assoc]

private theorem Preferred.reflect {x y z : ℝ} {n : ℕ} (p : Preferred x y z n) :
    Preferred (-x) (-y) (-z) n := by
  have eq (q : ℝ) : |-x - -q| = |x - q| := by rw [← neg_sub_neg, neg_neg, neg_neg, abs_sub_comm]
  constructor
  · rw [eq, eq]
    exact p.minimal
  · rw [eq, eq, neg_inj]
    exact p.even

private theorem Preferred.signed {x y z : ℝ} {n : ℕ} (p : Preferred x y z n)
    (neg other : Bool) (toward : |x - y| ≤ x) (pos : 0 ≤ z) :
    Preferred (signedBy neg x) (signedBy neg y) (signedBy other z) n := by
  have opposite : Preferred x y (-z) n := by
    rcases pos.eq_or_lt with eq | lt
    · rwa [← eq, neg_zero, eq]
    have further : |x - y| < |x - -z| :=
      (lt_of_le_of_lt toward (by linarith : x < x - -z)).trans_le (le_abs_self _)
    exact ⟨further.le, fun h => (further.ne h).elim⟩
  cases neg <;> cases other
  · exact p
  · exact opposite
  · simpa [signedBy] using opposite.reflect
  · exact p.reflect

/-- Decode a finite word on any valid grid, including a carried significand. -/
theorem encoded_value {s n : ℕ} {word : U64}
    (valid : Valid .binary64 s n) (eq : raw word = magnitudeBits .binary64 s n)
    (finite : Word.exponent word < 2047) :
    realValue word = signedBy (negative word) (n * spacing s) := by
  have decoded : decode .binary64 (raw word) = some (Word.magnitude word) :=
    decoded_word word finite
  rw [eq, encode_decode valid] at decoded
  split_ifs at decoded
  exact lattice_value (Option.some.inj decoded).symm

private theorem lattice_distance {s n : ℕ} {x : ℝ} (neg : Bool) (pos : 0 ≤ x)
    (low : s = 0 ∨ 2^52 * spacing s ≤ x) (near : Nearest (x / spacing s) n) :
    |signedBy neg (n * spacing s) - signedBy neg x| ≤ errorBound (signedBy neg x) := by
  have dist : |signedBy neg (n * spacing s) - signedBy neg x| = |x - n * spacing s| := by
    cases neg
    · exact abs_sub_comm _ _
    · simp only [signedBy, ↓reduceIte, neg_sub_neg]
  have mag : |signedBy neg x| = x := by cases neg <;> simp [signedBy, abs_of_nonneg pos]
  rw [dist, errorBound, mag]
  have bound := near.absolute.1
  rcases low with rfl | large
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

private theorem lattice_best {s n : ℕ} {x : ℝ} {neg : Bool} {word : U64}
    (valid : Valid .binary64 s n) (pos : 0 ≤ x) (low : s = 0 ∨ 2^52 * spacing s ≤ x)
    (near : Nearest (x / spacing s) n) (eq : raw word = magnitudeBits .binary64 s n)
    (sign : negative word = neg) (finite : Word.exponent word < 2047)
    (other : U64) (ok : Word.exponent other < 2047) :
    Preferred (signedBy neg x) (realValue word) (realValue other) word.val := by
  obtain ⟨t, m, admitted, _, point⟩ := decode_point (decoded_word other ok)
  rw [encoded_value valid eq finite, sign, lattice_value point]
  have toward : |x - n * spacing s| ≤ x := by
    simpa only [Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg pos] using
      (near.same_grid 0).minimal
  have best := (near.compare low admitted).signed neg (negative other) toward
    (mul_nonneg (Nat.cast_nonneg _) (spacing_pos t).le)
  have parity : word.val % 2 = n % 2 := by
    rw [← Nat.mod_mod_of_dvd word.val (show 2 ∣ 2^63 by decide)]
    change raw word % 2 = _
    rw [eq, magnitudeBits_parity]
  exact ⟨best.minimal, by rw [parity]; exact best.even⟩

theorem Rounded.correct {x : ℝ} {neg : Bool} {word : U64} (h : Rounded x neg word) :
    Correct (signedBy neg x) neg word := by
  have pos : 0 ≤ x := by
    cases h with
    | lattice _ _ _ positive => exact positive
    | beyond huge => exact le_trans (by positivity) huge
  have value : |signedBy neg x| = x := by cases neg <;> simp [signedBy, abs_of_nonneg pos]
  have range := h.range
  have finite : Word.exponent word < 2047 ↔ x < overflow := by
    rw [finite_iff, lt_iff_le_and_ne, and_iff_right range.bounded, Ne, range.infinite, not_le]
  cases h with
  | lattice s n valid _ low _ near encoding =>
    have eq := raw_eq valid encoding
    refine ⟨by rwa [value], by rwa [value], lattice_best valid pos low near eq range.sign, ?_⟩
    intro ok
    rw [encoded_value valid eq ok, range.sign]
    exact lattice_distance neg pos low near
  | beyond huge =>
    have none : ¬Word.exponent word < 2047 := by
      rw [finite, overflow_eq]
      exact not_lt_of_ge ((sub_le_self _ (by positivity)).trans huge)
    exact ⟨by rwa [value], by rwa [value], fun ok => (none ok).elim, fun ok => (none ok).elim⟩

theorem binary64_correct (xs : Words) (base : I64) (neg extra : Bool) (r : ℝ)
    (tail : Tail xs r extra) (within : Fits xs base.val) :
    rounding.binary64 xs base neg extra
      ⦃ word => Correct (signedBy neg (amount xs base.val r)) neg word ⦄ := by
  obtain ⟨word, call, result⟩ := spec_imp_exists (binary64_spec xs base neg extra r tail within)
  rw [call, spec_ok]
  exact result.correct

/-- info: 'Navier.ExactRoundCapture.binary64_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary64_correct

end
end Navier.ExactRoundCapture
