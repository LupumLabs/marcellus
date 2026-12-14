import Navier.Stokes3NormalJudgmentCapture.Meaning

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Inventory (radix)
open NavierStokes3NormalJudgmentCapture.Meaning (wordValue)

namespace NavierStokes3RationalDecoderPrep

set_option exponentiation.threshold 16384

def signedRatio (negative : Bool) (numerator denominator : Nat) : ℚ :=
  let q := (numerator : ℚ) / (denominator : ℚ)
  if negative then -q else q

/-- The natural-number counterpart of the branches in `CertificateRational::reduce`.
The calculation of the GCD and quotients by the Rust loops is a source obligation. -/
def reduceParts (negative : Bool) (numerator denominator : Nat) : Bool × Nat × Nat :=
  if numerator = 0 then (false, 0, 1)
  else
    let common := numerator.gcd denominator
    if common = 1 then (negative, numerator, denominator)
    else (negative, numerator / common, denominator / common)

theorem reduced_parts (negative : Bool) {numerator denominator : Nat}
    (positive : 0 < denominator) :
    let r := reduceParts negative numerator denominator
    0 < r.2.2 ∧ r.2.1.gcd r.2.2 = 1 ∧
      signedRatio r.1 r.2.1 r.2.2 = signedRatio negative numerator denominator := by
  dsimp only
  by_cases zero : numerator = 0
  · simp [reduceParts, signedRatio, zero]
  have divisors := Nat.gcd_div_gcd_div_gcd_of_pos_right (n := numerator) positive
  have outputPos := Nat.div_gcd_pos_of_pos_right numerator positive
  by_cases unit : numerator.gcd denominator = 1
  · simp [reduceParts, zero, unit, positive]
  rw [reduceParts, if_neg zero, if_neg unit]
  refine ⟨outputPos, divisors, ?_⟩
  have num := Nat.div_mul_cancel (Nat.gcd_dvd_left numerator denominator)
  have den := Nat.div_mul_cancel (Nat.gcd_dvd_right numerator denominator)
  have fraction : ((numerator / numerator.gcd denominator : Nat) : ℚ) /
      ((denominator / numerator.gcd denominator : Nat) : ℚ) =
      (numerator : ℚ) / (denominator : ℚ) := by
    apply (div_eq_div_iff (by exact_mod_cast outputPos.ne') (by exact_mod_cast positive.ne')).2
    have numQ : ((numerator / numerator.gcd denominator : Nat) : ℚ) *
        (numerator.gcd denominator : ℚ) = (numerator : ℚ) := by exact_mod_cast num
    have denQ : ((denominator / numerator.gcd denominator : Nat) : ℚ) *
        (numerator.gcd denominator : ℚ) = (denominator : ℚ) := by exact_mod_cast den
    rw [← numQ, ← denQ]
    ring
  simp only [signedRatio, fraction]

private theorem finite_signed_ratio (word : U64) (decoded : NavierArithmeticSource.binary64.Finite)
    (called : NavierArithmeticSource.binary64.Finite.from_bits word = ok (some decoded)) :
    signedRatio decoded.negative (decoded.magnitude.significand.val * 2 ^ decoded.magnitude.shift.val)
      (2 ^ 1074) = wordValue word := by
  have data := finite_decoded_return word decoded called
  rcases data with ⟨⟨_, magnitude, _, _⟩, flag⟩
  rw [unsigned_magnitude word] at magnitude
  rw [magnitude, flag]
  have denomCast : (((2 : Nat) ^ 1074 : Nat) : ℚ) = (2 : ℚ) ^ 1074 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  unfold signedRatio wordValue
  rw [denomCast]
  by_cases sign : word.val / 2 ^ 63 = 0
  · have dec : decide (word.val / 2 ^ 63 ≠ 0 ∧ decoded.magnitude.significand.val ≠ 0) = false :=
      decide_eq_false (fun h => h.1 sign)
    rw [dec, if_pos sign]
    rfl
  · by_cases zero : decoded.magnitude.significand.val = 0
    · have nominalZero : Word.magnitude word = 0 := by simpa [zero] using magnitude.symm
      rw [nominalZero]
      simp
    · rw [decide_eq_true (And.intro sign zero), if_neg sign]
      rfl

theorem reduced_decoder (word : U64) (decoded : NavierArithmeticSource.binary64.Finite)
    (called : NavierArithmeticSource.binary64.Finite.from_bits word = ok (some decoded)) :
    let r := reduceParts decoded.negative
      (decoded.magnitude.significand.val * 2 ^ decoded.magnitude.shift.val) (2 ^ 1074)
    0 < r.2.2 ∧ r.2.1.gcd r.2.2 = 1 ∧ signedRatio r.1 r.2.1 r.2.2 = wordValue word := by
  dsimp only
  have computed := reduced_parts decoded.negative (numerator :=
    decoded.magnitude.significand.val * 2 ^ decoded.magnitude.shift.val)
    (denominator := 2 ^ 1074) (Nat.two_pow_pos _)
  exact ⟨computed.1, computed.2.1, computed.2.2.trans (finite_signed_ratio word decoded called)⟩

theorem powers_of_two_gcd {odd shift count : Nat} (coprime : odd.gcd 2 = 1) :
    (odd * 2 ^ shift).gcd (2 ^ count) = 2 ^ min shift count := by
  have gcdOne (exponent : Nat) : odd.gcd (2 ^ exponent) = 1 :=
    Nat.gcd_pow_right_of_gcd_eq_one coprime
  rcases le_total shift count with h | h
  · obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left h, pow_add, Nat.mul_comm (2 ^ shift) _, Nat.gcd_mul_right, gcdOne, Nat.one_mul]
  · obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right h, pow_add]
    have parts : odd * (2 ^ count * 2 ^ delta) = (odd * 2 ^ delta) * 2 ^ count := by ac_rfl
    rw [parts]
    calc
      _ = ((odd * 2 ^ delta) * 2 ^ count).gcd (1 * 2 ^ count) := by rw [Nat.one_mul]
      _ = 2 ^ count := by rw [Nat.gcd_mul_right, Nat.gcd_one_right, Nat.one_mul]

private theorem word_fraction_zero (word : U64) (zero : Word.magnitude word = 0) :
    Word.exponent word = 0 ∧ Word.fraction word = 0 := by
  unfold Word.magnitude at zero
  split at zero
  · exact ⟨by assumption, zero⟩
  · have hp : 0 < 2 ^ (Word.exponent word - 1) := Nat.two_pow_pos _
    exact False.elim ((Nat.mul_pos (by omega) hp).ne' zero)

theorem is_signed_zero (word : U64) : Word.magnitude word = 0 ↔
    word = 0#u64 ∨ word = 9223372036854775808#u64 := by
  constructor
  · intro zero
    obtain ⟨exponent, fraction⟩ := word_fraction_zero word zero
    have noLowerBits : word.val % 2 ^ 63 = 0 := by
      have expMod : (word.val % 2 ^ 63) / 2 ^ 52 = Word.exponent word := by
        rw [← unsigned_value, ← unsigned_exponent word]
        unfold Word.exponent
        have h : (unsigned word).val / 2 ^ 52 < 2 ^ 11 := by
          rw [unsigned_value]
          apply (Nat.div_lt_iff_lt_mul (by decide)).2
          exact Nat.mod_lt _ (by decide)
        exact (Nat.mod_eq_of_lt h).symm
      have fracMod : (word.val % 2 ^ 63) % 2 ^ 52 = Word.fraction word := by
        rw [← unsigned_value, ← unsigned_fraction word]
        rfl
      have h := Nat.mod_add_div (word.val % 2 ^ 63) (2 ^ 52)
      rw [expMod, fracMod, exponent, fraction] at h
      omega
    have signBound : word.val / 2 ^ 63 < 2 :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by scalar_tac)
    have h := Nat.mod_add_div word.val (2 ^ 63)
    rw [noLowerBits] at h
    have casesSign : word.val / 2 ^ 63 = 0 ∨ word.val / 2 ^ 63 = 1 := by omega
    rcases casesSign with z | z
    · left; scalar_tac
    · right; scalar_tac
  · rintro (rfl | rfl) <;> rfl

/-- Finite packed bits fit both 160-limb shifts and give the original signed word.
The proof uses the already checked finite decoder and does not inspect the new extraction. -/
theorem finite_shift_inputs (word : U64) (decoded : NavierArithmeticSource.binary64.Finite)
    (called : NavierArithmeticSource.binary64.Finite.from_bits word = ok (some decoded)) :
    let numerator := decoded.magnitude.significand.val * 2 ^ decoded.magnitude.shift.val
    Word.exponent word < 2047 ∧ numerator < radix ^ 160 ∧ 0 < (2 : Nat) ^ 1074 ∧
      (2 : Nat) ^ 1074 < radix ^ 160 ∧
      signedRatio decoded.negative numerator (2 ^ 1074) = wordValue word ∧
      (numerator = 0 → decoded.negative = false) := by
  have data := finite_decoded_return word decoded called
  rcases data with ⟨⟨⟨bounded, _⟩, magnitude, significand, shift⟩, flag⟩
  rw [unsigned_exponent word] at bounded
  rw [unsigned_magnitude word] at magnitude
  dsimp only
  have small : decoded.magnitude.significand.val * 2 ^ decoded.magnitude.shift.val < 2 ^ 2098 := by
    calc
      _ ≤ decoded.magnitude.significand.val * 2 ^ 2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) shift)
      _ < 2 ^ 53 * 2 ^ 2045 := Nat.mul_lt_mul_of_pos_right significand (Nat.two_pow_pos _)
      _ = 2 ^ 2098 := by rw [← pow_add]
  have ample : 2 ^ 2098 ≤ radix ^ 160 := by
    change 2 ^ 2098 ≤ (2 ^ 64) ^ 160
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have denomRoom : (2 : Nat) ^ 1074 < radix ^ 160 := by
    change 2 ^ 1074 < (2 ^ 64) ^ 160
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  refine ⟨bounded, small.trans_le ample, Nat.two_pow_pos _, denomRoom, finite_signed_ratio word decoded called, ?_⟩
  intro zero
  have sigZero : decoded.magnitude.significand.val = 0 :=
    (Nat.mul_eq_zero.mp zero).resolve_right (Nat.two_pow_pos _).ne'
  simp [flag, sigZero]

/-- Both binary64 signed zeros are mapped to nonnegative `0/1` by the
checked finite decoder and the natural-number reduction counterpart. -/
theorem signed_zero_reduction (word : U64) (decoded : NavierArithmeticSource.binary64.Finite)
    (call : NavierArithmeticSource.binary64.Finite.from_bits word = ok (some decoded))
    (zero : word = 0#u64 ∨ word = 9223372036854775808#u64) :
    reduceParts decoded.negative (decoded.magnitude.significand.val * 2 ^ decoded.magnitude.shift.val)
      (2 ^ 1074) = (false, 0, 1) := by
  have data := finite_decoded_return word decoded call
  have mags := data.1.2.1.trans (unsigned_magnitude word)
  rw [mags, (is_signed_zero word).mpr zero]
  rfl

theorem nonfinite_first_stage (word : U64) (nonfinite : Word.exponent word = 2047) :
    NavierArithmeticSource.binary64.Finite.from_bits word = ok none :=
  finite_nonfinite word nonfinite

end NavierStokes3RationalDecoderPrep

/-- info: 'NavierStokes3RationalDecoderPrep.reduced_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderPrep.reduced_parts

/-- info: 'NavierStokes3RationalDecoderPrep.reduced_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderPrep.reduced_decoder

/-- info: 'NavierStokes3RationalDecoderPrep.powers_of_two_gcd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderPrep.powers_of_two_gcd

/-- info: 'NavierStokes3RationalDecoderPrep.finite_shift_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderPrep.finite_shift_inputs

/-- info: 'NavierStokes3RationalDecoderPrep.signed_zero_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderPrep.signed_zero_reduction

/-- info: 'NavierStokes3RationalDecoderPrep.nonfinite_first_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderPrep.nonfinite_first_stage
