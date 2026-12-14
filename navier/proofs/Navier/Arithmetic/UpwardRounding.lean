import Navier.Semantics.MagnitudeRounding
import Navier.Handoff.WordOrder

/-! Upward correction of nearest binary64 words in product units. -/
namespace Navier.SourceProofs.Arithmetic.UpwardRounding

open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Aeneas Navier.SourceProofs
open Navier.SourceProofs.Handoff.Rounding

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 8192

theorem positive_rounded_range {format : Format} {number word : Nat}
    (rounded : Rounded format false number word) : word ≤ format.infinity := by
  obtain ⟨highest, magnitude, result⟩ := rounded
  by_cases outside : normalFloor format + format.maxScale < highest
  · simp only [if_pos outside] at result
    have valid : Valid format format.maxScale (2 * format.hidden) :=
      ⟨Nat.le_refl _, Nat.le_refl _, Or.inr (by omega)⟩
    rw [result]
    simpa only [bits, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using magnitude_bound valid
  · simp only [if_neg outside] at result
    obtain ⟨index, nearest, result⟩ := result
    have valid := rounded_valid magnitude (by omega) nearest
    rw [result]
    simpa only [bits, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using magnitude_bound valid

theorem max_product_units :
    Word.magnitude (9218868437227405311#u64) * 2 ^ 1074 = (2 ^ 53 - 1) * 2 ^ 3119 := by
  have maximum : Word.magnitude (9218868437227405311#u64) = (2 ^ 53 - 1) * 2 ^ 2045 := by
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  rw [maximum, Nat.mul_assoc, ← pow_add]

theorem retained_least {number : Nat} {word : Std.U64}
    (rounded : Rounded .binary64 false number word.val) (finite : FiniteWord word)
    (above : number ≤ Word.magnitude word * 2 ^ 1074) :
    number ≤ Word.magnitude word * 2 ^ 1074 ∧
      ∀ other, FiniteWord other → other.val < word.val →
        Word.magnitude other * 2 ^ 1074 < number := by
  refine ⟨above, ?_⟩
  intro other other_finite before
  have nearest := finite_nearest_word rounded
    (Arithmetic.FiniteDecoding.decoded_word word (finite_admitted word finite).1)
    (finite_decoded other other_finite)
  change Nat.dist number (Word.magnitude word * 2 ^ 1074) ≤
    Nat.dist number (Word.magnitude other * 2 ^ 1074) at nearest
  have smaller : Word.magnitude other * 2 ^ 1074 < Word.magnitude word * 2 ^ 1074 :=
    Nat.mul_lt_mul_of_pos_right
      (magnitude_strict_mono other word other_finite finite before) (Nat.two_pow_pos _)
  by_contra failed
  unfold Nat.dist at nearest
  omega

theorem advanced_least {number : Nat} {word next : Std.U64}
    (rounded : Rounded .binary64 false number word.val) (finite : FiniteWord word)
    (next_finite : FiniteWord next) (successor : next.val = word.val + 1)
    (below : Word.magnitude word * 2 ^ 1074 < number) :
    number ≤ Word.magnitude next * 2 ^ 1074 ∧
      ∀ other, FiniteWord other → other.val < next.val →
        Word.magnitude other * 2 ^ 1074 < number := by
  have nearest := finite_nearest_word rounded
    (Arithmetic.FiniteDecoding.decoded_word word (finite_admitted word finite).1)
    (finite_decoded next next_finite)
  change Nat.dist number (Word.magnitude word * 2 ^ 1074) ≤
    Nat.dist number (Word.magnitude next * 2 ^ 1074) at nearest
  have larger : Word.magnitude word * 2 ^ 1074 < Word.magnitude next * 2 ^ 1074 :=
    Nat.mul_lt_mul_of_pos_right
      (magnitude_strict_mono word next finite next_finite (by omega)) (Nat.two_pow_pos _)
  have above : number ≤ Word.magnitude next * 2 ^ 1074 := by
    unfold Nat.dist at nearest
    omega
  refine ⟨above, ?_⟩
  intro other other_finite before
  have smaller := magnitude_mono other word other_finite finite (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 1074) smaller) below

private theorem overflow_magnitude_above_max {number : Nat}
    (overflow : OverflowMagnitude .binary64 number) :
    Word.magnitude (9218868437227405311#u64) * 2 ^ 1074 < number := by
  rw [max_product_units]
  norm_num [OverflowMagnitude, Format.hidden, Format.fractionBits, Format.maxScale, minimumShift]
    at overflow ⊢
  omega

theorem overflow_above_max {number word : Nat}
    (rounded : Rounded .binary64 false number word)
    (raw_infinity : word = (Format.binary64).infinity) :
    Word.magnitude (9218868437227405311#u64) * 2 ^ 1074 < number := by
  have overflow : OverflowMagnitude .binary64 number := by
    apply (rounded_overflow_iff rounded).mp
    have small : (Format.binary64).infinity < (Format.binary64).signBit := by decide
    rw [raw_infinity, Nat.mod_eq_of_lt small]
  exact overflow_magnitude_above_max overflow

end Navier.SourceProofs.Arithmetic.UpwardRounding

/-- info: 'Navier.SourceProofs.Arithmetic.UpwardRounding.positive_rounded_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpwardRounding.positive_rounded_range

/-- info: 'Navier.SourceProofs.Arithmetic.UpwardRounding.max_product_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpwardRounding.max_product_units

/-- info: 'Navier.SourceProofs.Arithmetic.UpwardRounding.retained_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpwardRounding.retained_least

/-- info: 'Navier.SourceProofs.Arithmetic.UpwardRounding.advanced_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpwardRounding.advanced_least

/-- info: 'Navier.SourceProofs.Arithmetic.UpwardRounding.overflow_above_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpwardRounding.overflow_above_max
