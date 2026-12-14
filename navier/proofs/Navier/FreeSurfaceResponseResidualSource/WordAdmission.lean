import Navier.FreeSurfaceResponseResidualSource.FunsParts.Reconstruction
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic
import Navier.FreeSurfaceResponse.ResidualWords

/-! Exact word admission at the actual source boundary. Finite signed zeros
remain admitted, and the decoder retains their stored sign. Scaling normalizes
zero and permits capacity refusal. Its fractional-bit bound protects the native
i32 cast; it is separate from the source's checked magnitude capacity. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square
open Navier.SourceProofs.Accumulation

namespace Navier.FreeSurfaceResponseResidualSource.WordAdmission

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual
open Navier.Semantics.BinaryEncoding

private def bits (value : Nat) : Nat := if value = 0 then 0 else value.log2 + 1

private theorem bits_step (value : Nat) (nonzero : value ≠ 0) :
    bits value = bits (value / 2) + 1 := by
  by_cases large : 2 ≤ value
  · have divided : value / 2 ≠ 0 := by omega
    simp only [bits, if_neg nonzero, if_neg divided, Nat.log2_def value, if_pos large]
  · have one : value = 1 := by omega
    simp [one, bits]

private theorem bits_bound (value : U64) : bits value.val ≤ 64 := by
  by_cases zero : value.val = 0
  · simp [bits, zero]
  · have small : value.val.log2 < 64 := (Nat.log2_lt zero).2 value.bv.isLt
    simp only [bits, if_neg zero]
    omega

theorem bit_length_loop_spec (initial : U64) (count : I32)
    (nonnegative : 0 ≤ count.val) (bounded : count.val + bits initial.val ≤ 64) :
    bit_length_loop initial count ⦃ result =>
      result.val = count.val + bits initial.val ∧ 0 ≤ result.val ∧ result.val ≤ 64 ⦄ := by
  unfold bit_length_loop
  apply loop.spec_decr_nat
    (measure := fun (value, _) => value.val)
    (inv := fun (value, index) => 0 ≤ index.val ∧
      index.val + bits value.val = count.val + bits initial.val)
    (post := fun result => result.val = count.val + bits initial.val ∧
      0 ≤ result.val ∧ result.val ≤ 64)
    (body := fun (value, index) => bit_length_loop.body value index)
    (x := (initial, count))
  · rintro ⟨value, index⟩ ⟨lower, equation⟩
    dsimp only
    by_cases zero : value = 0#u64
    · have zero_value : value.val = 0 := by rw [zero]; rfl
      simp only [bit_length_loop.body, zero, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, spec_ok]
      have finished : index.val = count.val + bits initial.val := by
        simpa only [zero_value, show bits 0 = 0 from rfl, Nat.cast_zero, add_zero] using equation
      exact ⟨finished, lower, by omega⟩
    · have positive : value.val ≠ 0 := by scalar_tac
      have flag : (value != 0#u64) = true := by simp [zero]
      obtain ⟨half, shifted, shifted_value, _⟩ := spec_imp_exists
        (U64.ShiftRight_IScalar_spec value 1#i32 (by decide) (by decide))
      have half_value : half.val = value.val / 2 := by
        simpa [Nat.shiftRight_eq_div_pow] using shifted_value
      have step := bits_step value.val positive
      obtain ⟨next, added, added_value⟩ := spec_imp_exists
        (I32.add_spec (x := index) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      have next_value : next.val = index.val + 1 := by scalar_tac
      simp only [bit_length_loop.body, flag, ↓reduceIte, shifted,
        bind_tc_ok, added, spec_ok]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [next_value, half_value]
        exact_mod_cast (by omega : index.val + 1 + (bits (value.val / 2) : ℤ) =
          count.val + bits initial.val)
      · rw [half_value]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero positive) (by decide)
  · exact ⟨nonnegative, rfl⟩

theorem bit_length_spec (word : U64) :
    bit_length word ⦃ result =>
      result.val = (if word.val = 0 then 0 else (word.val.log2 + 1 : Nat)) ∧
      0 ≤ result.val ∧ result.val ≤ 64 ⦄ := by
  simpa only [bit_length, show (0#i32 : I32).val = 0 from rfl, zero_add, bits] using
    bit_length_loop_spec word 0#i32 (by decide) (by
      have bound := bits_bound word
      simp only [show (0#i32 : I32).val = 0 from rfl, zero_add]
      exact_mod_cast bound)

private theorem low_bit_value (word : U64) :
    (word &&& 1#u64).val = word.val % 2 := by
  simp only [UScalar.val_and]
  change word.val &&& (2 ^ 1 - 1) = word.val % 2 ^ 1
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Halving a positive even mantissa conserves its exact subnormal-unit value. -/
theorem parts_loop_spec (mantissa : U64) (power : I32)
    (nonzero : mantissa.val ≠ 0) (lower : -1074 ≤ power.val)
    (top : power.val + (mantissa.val.log2 : ℤ) ≤ 1023) :
    parts_loop mantissa power ⦃ result =>
      result.1.val ≠ 0 ∧ result.1.val ≤ mantissa.val ∧
      -1074 ≤ result.2.val ∧ result.2.val + (result.1.val.log2 : ℤ) ≤ 1023 ∧
      result.1.val * 2 ^ (result.2.val + 1074).toNat =
        mantissa.val * 2 ^ (power.val + 1074).toNat ∧ result.1.val % 2 = 1 ⦄ := by
  unfold parts_loop
  apply loop.spec_decr_nat
    (measure := fun (word, _) => word.val)
    (inv := fun (word, exponent) => word.val ≠ 0 ∧ word.val ≤ mantissa.val ∧
      -1074 ≤ exponent.val ∧ exponent.val + (word.val.log2 : ℤ) ≤ 1023 ∧
      word.val * 2 ^ (exponent.val + 1074).toNat =
        mantissa.val * 2 ^ (power.val + 1074).toNat)
    (post := fun result : U64 × I32 => result.1.val ≠ 0 ∧ result.1.val ≤ mantissa.val ∧
      -1074 ≤ result.2.val ∧ result.2.val + (result.1.val.log2 : ℤ) ≤ 1023 ∧
      result.1.val * 2 ^ (result.2.val + 1074).toNat =
        mantissa.val * 2 ^ (power.val + 1074).toNat ∧ result.1.val % 2 = 1)
    (body := fun (word, exponent) => parts_loop.body word exponent)
    (x := (mantissa, power))
  · rintro ⟨word, exponent⟩ ⟨positive, within, floor, ceiling, equation⟩
    dsimp only
    by_cases even : word &&& 1#u64 = 0#u64
    · have remainder : word.val % 2 = 0 := by
        have bit := low_bit_value word
        rw [even] at bit
        exact bit.symm
      have large : 2 ≤ word.val := by omega
      obtain ⟨half, shifted, shifted_value, _⟩ := spec_imp_exists
        (U64.ShiftRight_IScalar_spec word 1#i32 (by decide) (by decide))
      have half_value : half.val = word.val / 2 := by
        simpa [Nat.shiftRight_eq_div_pow] using shifted_value
      have half_positive : half.val ≠ 0 := by omega
      have half_split : word.val = half.val * 2 := by omega
      have logarithm : word.val.log2 = half.val.log2 + 1 := by
        simpa only [half_value, if_pos large] using Nat.log2_def word.val
      obtain ⟨next, added, added_value⟩ := spec_imp_exists
        (I32.add_spec (x := exponent) (y := 1#i32)
          (by rw [I32.min_eq, show (1#i32 : I32).val = 1 from rfl]; omega)
          (by rw [I32.max_eq, show (1#i32 : I32).val = 1 from rfl]; omega))
      have next_value : next.val = exponent.val + 1 := by
        simpa only [show (1#i32 : I32).val = 1 from rfl] using added_value
      have next_power : (next.val + 1074).toNat = (exponent.val + 1074).toNat + 1 := by omega
      simp! only [parts_loop.body, lift, bind_tc_ok, if_pos even, shifted, added, spec_ok]
      refine ⟨⟨half_positive, by omega, by omega, ?_, ?_⟩, ?_⟩
      · rw [next_value]
        omega
      · rw [next_power, pow_succ, ← equation, half_split]
        ring
      · rw [half_value]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero positive) (by decide)
    · have bit_nonzero : word.val % 2 ≠ 0 := by
        intro zero
        apply even
        have bit := low_bit_value word
        rw [zero] at bit
        scalar_tac
      have odd : word.val % 2 = 1 := by omega
      simp! only [parts_loop.body, lift, bind_tc_ok, if_neg even, spec_ok]
      exact ⟨positive, within, floor, ceiling, equation, odd⟩
  · exact ⟨nonzero, Nat.le_refl _, lower, top, rfl⟩

private theorem magnitude_decode (word : U64) (finite : Navier.SourceProofs.Word.exponent word < 2047) :
    decode .binary64 (word.val % 2^63) = some (Navier.SourceProofs.Word.magnitude word) := by
  have exp : word.val % 2^63 / 2^52 = Navier.SourceProofs.Word.exponent word := by
    change word.val % 2^63 / 2^52 = word.val / 2^52 % 2^11
    rw [show (2^63 : Nat) = 2^52 * 2^11 by norm_num, Nat.mod_mul_right_div_self]
  have frac : word.val % 2^63 % 2^52 = Navier.SourceProofs.Word.fraction word := by
    change word.val % 2^63 % 2^52 = word.val % 2^52
    apply Nat.mod_mod_of_dvd
    exact ⟨2^11, by norm_num⟩
  have below : word.val % 2^63 < 2047 * 2^52 := by
    have decomposition := Nat.div_add_mod (word.val % 2^63) (2^52)
    rw [exp] at decomposition
    have fractional := Nat.mod_lt (word.val % 2^63) (by norm_num : 0 < 2^52)
    omega
  change (if word.val % 2^63 < 2047 * 2^52 then
    some (if word.val % 2^63 / 2^52 = 0 then word.val % 2^63 % 2^52
      else (2^52 + word.val % 2^63 % 2^52) * 2^(word.val % 2^63 / 2^52 - 1))
    else none) = _
  rw [if_pos below, exp, frac]
  rfl

theorem rationalWord_magnitude (word : U64) (finite : Navier.SourceProofs.Word.exponent word < 2047) :
    Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val =
      if word.val / 2^63 = 0 then (Navier.SourceProofs.Word.magnitude word : ℚ) / 2^1074
      else -(Navier.SourceProofs.Word.magnitude word : ℚ) / 2^1074 := by
  rw [Navier.FreeSurfaceResponse.ResidualWords.rationalWord, magnitude_decode word finite]

def partsValue (part : Parts) : ℚ :=
  (if part.negative then -(part.mantissa.val : ℚ) else (part.mantissa.val : ℚ)) *
    (2 : ℚ) ^ part.exponent.val

structure Decoded (word : U64) (part : Parts) : Prop where
  finite : Navier.SourceProofs.Word.exponent word < 2047
  negative : part.negative = decide (word.val / 2^63 ≠ 0)
  lower : -1074 ≤ part.exponent.val
  upper : part.exponent.val ≤ 1023
  odd : part.mantissa.val ≠ 0 → part.mantissa.val % 2 = 1
  magnitude : part.mantissa.val * 2 ^ (part.exponent.val + 1074).toNat =
    Navier.SourceProofs.Word.magnitude word
  exact : partsValue part = Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val

def PartsMeaning (word : U64) (returned : Option Parts) : Prop :=
  (returned = none ↔ Navier.SourceProofs.Word.exponent word = 2047) ∧
    match returned with
    | none => True
    | some part => Decoded word part

private theorem dyadic_units (mantissa : Nat) (power : ℤ) (lower : -1074 ≤ power) :
    (mantissa : ℚ) * (2 : ℚ)^power =
      (mantissa * 2^(power + 1074).toNat : Nat) / (2^1074 : ℚ) := by
  have count : power = ((power + 1074).toNat : ℤ) - (1074 : Nat) := by omega
  have powers : (2 : ℚ)^power = (2 : ℚ)^((power + 1074).toNat) / (2 : ℚ)^1074 := by
    calc
      _ = (2 : ℚ)^(((power + 1074).toNat : ℤ) - (1074 : Nat)) := congrArg _ count
      _ = _ := zpow_natCast_sub_natCast₀ (by norm_num) _ _
  rw [powers]
  push_cast
  exact (mul_div_assoc _ _ _).symm

private theorem partsValue_units (part : Parts) (lower : -1074 ≤ part.exponent.val) :
    partsValue part = if part.negative then
      -((part.mantissa.val * 2^(part.exponent.val + 1074).toNat : Nat) : ℚ) / (2^1074 : ℚ)
      else (part.mantissa.val * 2^(part.exponent.val + 1074).toNat : Nat) / (2^1074 : ℚ) := by
  unfold partsValue
  by_cases negative : part.negative = true
  · rw [if_pos negative, if_pos negative, neg_mul, dyadic_units _ _ lower]
    exact (neg_div _ _).symm
  · rw [if_neg negative, if_neg negative, dyadic_units _ _ lower]

private theorem decoded_of_units (word : U64) (part : Parts)
    (finite : Navier.SourceProofs.Word.exponent word < 2047)
    (negative : part.negative = decide (word.val / 2^63 ≠ 0))
    (lower : -1074 ≤ part.exponent.val) (upper : part.exponent.val ≤ 1023)
    (odd : part.mantissa.val ≠ 0 → part.mantissa.val % 2 = 1)
    (magnitude : part.mantissa.val * 2^(part.exponent.val + 1074).toNat =
      Navier.SourceProofs.Word.magnitude word) : Decoded word part := by
  refine ⟨finite, negative, lower, upper, odd, magnitude, ?_⟩
  rw [partsValue_units part lower, magnitude, rationalWord_magnitude word finite, negative]
  by_cases sign : word.val / 2^63 = 0
  · simp only [sign, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [sign, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

private theorem log2_small (value : U64) (small : value.val < 2^53) : value.val.log2 ≤ 52 := by
  by_cases zero : value.val = 0
  · simp [zero]
  · have logarithm := (Nat.log2_lt zero).2 small
    omega

private theorem initial_parts (word exp frac : U64)
    (exp_value : exp.val = Navier.SourceProofs.Word.exponent word)
    (frac_value : frac.val = Navier.SourceProofs.Word.fraction word)
    (finite : Navier.SourceProofs.Word.exponent word < 2047) :
    ∃ mantissa power,
      (if exp != 0#u64 then do
        let mantissa ← lift (frac ||| 4503599627370496#u64)
        let converted ← lift (UScalar.hcast .I32 exp)
        let power ← converted - 1075#i32
        ok (mantissa, power)
      else ok (frac, (-1074)#i32)) = ok (mantissa, power) ∧
      -1074 ≤ power.val ∧ power.val + (mantissa.val.log2 : ℤ) ≤ 1023 ∧
      mantissa.val * 2^(power.val + 1074).toNat = Navier.SourceProofs.Word.magnitude word := by
  by_cases zero : exp = 0#u64
  · have exp_zero : Navier.SourceProofs.Word.exponent word = 0 := by scalar_tac
    have small : frac.val < 2^53 := by
      rw [frac_value]
      have bound := Navier.SourceProofs.Word.fraction_bound word
      omega
    refine ⟨frac, (-1074)#i32, ?_, by decide, ?_, ?_⟩
    · simp [zero]
    · have log := log2_small frac small
      norm_num
      omega
    · simp [Navier.SourceProofs.Word.magnitude, exp_zero, frac_value]
  · have nonzero : Navier.SourceProofs.Word.exponent word ≠ 0 := by scalar_tac
    have flag : (exp != 0#u64) = true := by simp [zero]
    have cast_value : (UScalar.hcast .I32 exp).val = exp.val := by
      have conversion := UScalar.hcast_inBounds_spec .I32 exp (by scalar_tac)
      simpa only [lift, spec_ok] using conversion
    obtain ⟨power, subtracted, power_value⟩ := spec_imp_exists
      (I32.sub_spec (x := UScalar.hcast .I32 exp) (y := 1075#i32) (by scalar_tac) (by scalar_tac))
    have power_eq : power.val = (Navier.SourceProofs.Word.exponent word : ℤ) - 1075 := by
      simpa only [cast_value, exp_value, show (1075#i32 : I32).val = 1075 from rfl] using power_value
    have mantissa_value : (frac ||| 4503599627370496#u64).val =
        2^52 + Navier.SourceProofs.Word.fraction word := by
      simp only [UScalar.val_or, frac_value, Nat.or_comm]
      change 2^52 ||| Navier.SourceProofs.Word.fraction word = _
      simpa only [Nat.mul_one] using
        (Nat.two_pow_add_eq_or_of_lt (Navier.SourceProofs.Word.fraction_bound word) 1).symm
    have small : (frac ||| 4503599627370496#u64).val < 2^53 := by
      rw [mantissa_value]
      have bound := Navier.SourceProofs.Word.fraction_bound word
      omega
    have count : (power.val + 1074).toNat = Navier.SourceProofs.Word.exponent word - 1 := by omega
    refine ⟨frac ||| 4503599627370496#u64, power, ?_, by omega, ?_, ?_⟩
    · simp! only [flag, ↓reduceIte, lift, bind_tc_ok, subtracted]
    · have log := log2_small (frac ||| 4503599627370496#u64) small
      omega
    · rw [mantissa_value, count]
      simp only [Navier.SourceProofs.Word.magnitude, if_neg nonzero]

set_option backward.isDefEq.respectTransparency false in
theorem parts_spec (word : U64) : parts word ⦃ returned => PartsMeaning word returned ⦄ := by
  obtain ⟨shifted, shifted_eq, shifted_value, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  have exp_value := Navier.SourceProofs.Word.exponent_value word shifted (by simpa using shifted_value)
  unfold parts
  rw [shifted_eq, bind_tc_ok]
  simp! only [lift, bind_tc_ok]
  by_cases nonfinite : shifted &&& 2047#u64 = 2047#u64
  · have maximum : Navier.SourceProofs.Word.exponent word = 2047 := by scalar_tac
    simp only [if_pos nonfinite, spec_ok, PartsMeaning, maximum]
    trivial
  · have finite : Navier.SourceProofs.Word.exponent word < 2047 := by
      have bound := Navier.SourceProofs.Word.exponent_bound word
      scalar_tac
    rw [if_neg nonfinite, Navier.SourceProofs.Word.hidden_bit, bind_tc_ok,
      Navier.SourceProofs.Word.fraction_mask, bind_tc_ok]
    obtain ⟨mantissa, power, initial, lower, top, units⟩ := initial_parts word
      (shifted &&& 2047#u64) (word &&& 4503599627370495#u64)
      exp_value (Navier.SourceProofs.Word.fraction_value word) finite
    simp only [lift, bind_tc_ok] at initial
    rw [initial, bind_tc_ok]
    dsimp! only
    obtain ⟨sign, sign_eq, sign_value, _⟩ := spec_imp_exists
      (U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
    have sign_val : sign.val = word.val / 2^63 := by
      simpa [Nat.shiftRight_eq_div_pow] using sign_value
    have negative : (sign != 0#u64) = decide (word.val / 2^63 ≠ 0) := by
      by_cases zero : sign = 0#u64
      · have zero_val : word.val / 2^63 = 0 := by scalar_tac
        simp only [zero, bne_self_eq_false, zero_val, ne_eq, not_true_eq_false, decide_false]
      · have nonzero_val : word.val / 2^63 ≠ 0 := by scalar_tac
        have flag : (sign != 0#u64) = true := by simp [zero]
        simp only [flag, decide_eq_true nonzero_val]
    by_cases zero : mantissa = 0#u64
    · have zero_val : mantissa.val = 0 := by rw [zero]; rfl
      simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        sign_eq, bind_tc_ok, spec_ok]
      refine ⟨by simp; omega, ?_⟩
      apply decoded_of_units word _ finite negative lower (by change power.val ≤ 1023; omega) (by simp)
      simpa only [zero] using units
    · have nonzero : mantissa.val ≠ 0 := by scalar_tac
      have flag : (mantissa != 0#u64) = true := by simp [zero]
      obtain ⟨⟨normalized, exponent⟩, normalized_eq, positive, _, floor, ceiling, preserved, odd⟩ :=
        spec_imp_exists (parts_loop_spec mantissa power nonzero lower top)
      dsimp! only at positive floor ceiling preserved odd
      simp! only [flag, ↓reduceIte, normalized_eq, bind_tc_ok, sign_eq, spec_ok]
      refine ⟨by simp; omega, ?_⟩
      apply decoded_of_units word _ finite negative floor (by change exponent.val ≤ 1023; omega) (fun _ => odd)
      exact preserved.trans units

theorem parts_successful (word : U64) (part : Parts) (called : parts word = ok (some part)) :
    Decoded word part := by
  have result := parts_spec word
  have meaning : PartsMeaning word (some part) := by simpa only [called, spec_ok] using result
  exact meaning.2

theorem parts_signed_zeros :
    parts 0#u64 = ok (some ⟨0#u64, (-1074)#i32, false⟩) ∧
    parts 9223372036854775808#u64 = ok (some ⟨0#u64, (-1074)#i32, true⟩) := by
  exact ⟨rfl, rfl⟩

def Normalized {N : Usize} (output : arithmetic.Integer N) : Prop :=
  Navier.SourceProofs.Arithmetic.denote output.magnitude = 0 → output.negative = false

def ScaledMeaning {N : Usize} (word : U64) (fractional_bits : U32)
    (returned : core.result.Result (arithmetic.Integer N) arithmetic.Capacity) : Prop :=
  SignedArithmetic.Meaning (fun output => Navier.SourceProofs.Word.exponent word < 2047 ∧
    (SignedArithmetic.denote output : ℚ) / (2 : ℚ)^fractional_bits.val =
      Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val ∧ Normalized output) returned

/- The remaining expression after the actual nonnegative-shift and width
guards, with the same casts, writes, high-word branch and signed constructor. -/
private def pack (mantissa : U64) (shift : I32) (negative : Bool) :
    Result (core.result.Result (arithmetic.Integer 4#usize) arithmetic.Capacity) := do
  let converted ← lift (IScalar.hcast .Usize shift)
  let index ← converted / 64#usize
  let converted32 ← lift (IScalar.hcast .U32 shift)
  let offset ← converted32 % 64#u32
  let words := Array.repeat 4#usize 0#u64
  let (_, back) ← Array.index_mut_usize words index
  let low ← mantissa <<< offset
  let words1 ←
    if offset != 0#u32 then do
      let next ← index + 1#usize
      if next < 4#usize then do
        let inverse ← 64#u32 - offset
        let words2 := back low
        let high ← mantissa >>> inverse
        Array.update words2 next high
      else ok (back low)
    else ok (back low)
  let register ← reference.Register.from_limbs words1
  let output ← arithmetic.Integer.signed register negative
  ok (.Ok output)

private theorem one_limb_value {N : Usize} (index : Usize) (word : U64)
    (inside : index.val < N.val) :
    value ((Array.repeat N 0#u64).set index word).val N.val = word.val * radix^index.val := by
  have updated := value_set_weight (Array.repeat N 0#u64) index word N.val inside (Nat.le_refl _)
  have zero : (Array.repeat N 0#u64).val[index.val]! = 0#u64 := by
    simp only [Array.repeat_val, List.getElem!_replicate _ inside]
  simpa only [zero, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero,
    Navier.SourceProofs.Tolerance.value_repeat_zero _ (Nat.le_refl _), zero_add] using updated

private theorem signed_words {N : Usize} (words : Array U64 N) (negative : Bool) (magnitude : Nat)
    (exact : value words.val N.val = magnitude) :
    (do
      let register ← reference.Register.from_limbs words
      let output ← arithmetic.Integer.signed register negative
      ok (core.result.Result.Ok output)) ⦃ returned =>
      SignedArithmetic.Meaning (fun output =>
        SignedArithmetic.denote output = (if negative then -(magnitude : ℤ) else (magnitude : ℤ)) ∧
        Normalized output) returned ⦄ := by
  obtain ⟨output, called, equation, same, canonical⟩ := spec_imp_exists
    (SignedArithmetic.signed_value (⟨words⟩ : reference.Register N) negative)
  change (do
    let output ← arithmetic.Integer.signed (⟨words⟩ : reference.Register N) negative
    ok (core.result.Result.Ok output)) ⦃ _ ⦄
  rw [called, bind_tc_ok, spec_ok]
  have magnitude_eq : Navier.SourceProofs.Arithmetic.denote (⟨words⟩ : reference.Register N) = magnitude := exact
  refine ⟨?_, ?_⟩
  · simpa only [magnitude_eq] using equation
  · intro zero
    apply canonical
    simpa only [same] using zero

set_option backward.isDefEq.respectTransparency false in
private theorem pack_spec (mantissa : U64) (shift : I32) (negative : Bool)
    (nonnegative : 0 ≤ shift.val) (small : shift.val < 256)
    (fits : mantissa.val * 2^shift.val.toNat < 2^256) :
    pack mantissa shift negative ⦃ returned => SignedArithmetic.Meaning (fun output =>
      SignedArithmetic.denote output =
        (if negative then -((mantissa.val * 2^shift.val.toNat : Nat) : ℤ)
          else ((mantissa.val * 2^shift.val.toNat : Nat) : ℤ)) ∧
      Normalized output) returned ⦄ := by
  have cast_value : ((IScalar.hcast .Usize shift).val : ℤ) = shift.val := by
    have converted := IScalar.hcast_inBounds_spec .Usize shift (by scalar_tac)
    simpa only [lift, spec_ok] using converted
  have cast32_value : ((IScalar.hcast .U32 shift).val : ℤ) = shift.val := by
    have converted := IScalar.hcast_inBounds_spec .U32 shift (by scalar_tac)
    simpa only [lift, spec_ok] using converted
  obtain ⟨index, divided, index_value⟩ := spec_imp_exists
    (Usize.div_spec (IScalar.hcast .Usize shift) (y := 64#usize) (by decide))
  obtain ⟨offset, remainder, offset_value⟩ := spec_imp_exists
    (U32.rem_spec (IScalar.hcast .U32 shift) (y := 64#u32) (by decide))
  have index_eq : index.val = shift.val.toNat / 64 := by scalar_tac
  have offset_eq : offset.val = shift.val.toNat % 64 := by scalar_tac
  have inside : index.val < 4 := by omega
  have offset_small : offset.val < 64 := by omega
  have decomposed : 64 * index.val + offset.val = shift.val.toNat := by omega
  obtain ⟨⟨old, back⟩, accessed, _, back_eq⟩ := spec_imp_exists
    (Array.index_mut_usize_spec (Array.repeat 4#usize 0#u64) index (by scalar_tac))
  rw [back_eq] at accessed
  obtain ⟨low, shifted, low_value, _⟩ := spec_imp_exists (U64.ShiftLeft_spec mantissa offset offset_small)
  have low_eq : low.val = (mantissa.val * 2^offset.val) % radix := by
    simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
  unfold pack
  simp! only [lift, bind_tc_ok, divided, remainder, accessed, shifted]
  by_cases offset_zero : offset = 0#u32
  · have offset_zero_val : offset.val = 0 := by rw [offset_zero]; rfl
    have low_exact : low.val = mantissa.val := by
      rw [low_eq, offset_zero_val, pow_zero, mul_one]
      exact Nat.mod_eq_of_lt mantissa.bv.isLt
    have value_exact : value ((Array.repeat 4#usize 0#u64).set index low).val 4 =
        mantissa.val * 2^shift.val.toNat := by
      have stored : value ((Array.repeat 4#usize 0#u64).set index low).val 4 = low.val * radix^index.val := by
        simpa only [show (4#usize : Usize).val = 4 from rfl] using
          one_limb_value (N := 4#usize) index low
            (by simpa only [show (4#usize : Usize).val = 4 from rfl] using inside)
      rw [stored, low_exact, ← decomposed, offset_zero_val]
      simp only [add_zero, radix, ← pow_mul]
    simp only [offset_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    exact signed_words _ negative _ value_exact
  · have flag : (offset != 0#u32) = true := by simp [offset_zero]
    obtain ⟨next, added, added_value⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have next_eq : next.val = index.val + 1 := by scalar_tac
    simp only [flag, ↓reduceIte, added, bind_tc_ok]
    by_cases next_inside : next < 4#usize
    · have next_bound : next.val < 4 := by scalar_tac
      obtain ⟨inverse, subtracted, inverse_value⟩ := spec_imp_exists
        (U32.sub_spec (x := 64#u32) (y := offset) (by scalar_tac))
      have inverse_eq : inverse.val = 64 - offset.val := by scalar_tac
      have inverse_small : inverse.val < 64 := by scalar_tac
      obtain ⟨high, right_shift, high_value, _⟩ := spec_imp_exists
        (U64.ShiftRight_spec mantissa inverse inverse_small)
      have high_eq : high.val = mantissa.val / 2^(64-offset.val) := by
        simpa only [Nat.shiftRight_eq_div_pow, inverse_eq] using high_value
      obtain ⟨updated, update, same⟩ := spec_imp_exists
        (Array.update_spec ((Array.repeat 4#usize 0#u64).set index low) next high (by scalar_tac))
      subst updated
      rw [if_pos next_inside, subtracted, bind_tc_ok, right_shift, bind_tc_ok, update, bind_tc_ok]
      apply signed_words
      rw [Navier.SourceProofs.Tolerance.two_limb_value (N := 4#usize) index next low high
          (by simpa only [show (4#usize : Usize).val = 4 from rfl] using inside)
          (by simpa only [show (4#usize : Usize).val = 4 from rfl] using next_bound) (by omega),
        low_eq, high_eq, next_eq]
      have split := Navier.SourceProofs.Word.scaled_limb_split mantissa.val index.val offset.val (by omega)
      simpa only [decomposed] using split
    · have last : index.val = 3 := by scalar_tac
      have high_zero : mantissa.val / 2^(64-offset.val) = 0 := by
        have split := Navier.SourceProofs.Word.scaled_limb_split mantissa.val index.val offset.val (by omega)
        rw [decomposed] at split
        have high_le : (mantissa.val / 2^(64-offset.val)) * radix^(index.val+1) ≤
            mantissa.val * 2^shift.val.toNat := by omega
        have high_bound : (mantissa.val / 2^(64-offset.val)) * radix^4 < radix^4 := by
          simpa only [last, show (3:Nat)+1=4 from rfl, radix, ← pow_mul] using
            (Nat.lt_of_le_of_lt high_le fits)
        have positive : 0 < radix^4 := by positivity
        have one : mantissa.val / 2^(64-offset.val) < 1 := by
          apply (Nat.mul_lt_mul_right positive).mp
          simpa only [one_mul] using high_bound
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ one)
      rw [if_neg next_inside, bind_tc_ok]
      apply signed_words
      rw [one_limb_value (N := 4#usize) index low inside, low_eq]
      have split := Navier.SourceProofs.Word.scaled_limb_split mantissa.val index.val offset.val (by omega)
      simpa only [high_zero, zero_mul, add_zero, decomposed] using split

private theorem scaled_dyadic (mantissa shift fractional : Nat) (power : ℤ)
    (shift_value : (shift : ℤ) = power + fractional) :
    ((mantissa * 2^shift : Nat) : ℚ) / (2 : ℚ)^fractional =
      (mantissa : ℚ) * (2 : ℚ)^power := by
  have powers : (2 : ℚ)^shift = (2 : ℚ)^power * (2 : ℚ)^fractional := by
    rw [← zpow_natCast, shift_value, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  push_cast
  rw [powers]
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The fractional-bit premise prevents the source u32-to-i32 cast from wrapping.
The source's own shift and width branches establish every magnitude bound. -/
theorem scaled_small_spec (word : U64) (fractional_bits : U32)
    (fractional_bound : fractional_bits.val < 256) :
    scaled_small word fractional_bits ⦃ returned => ScaledMeaning word fractional_bits returned ⦄ := by
  obtain ⟨returned, decoded_call, meaning⟩ := spec_imp_exists (parts_spec word)
  rw [scaled_small, decoded_call, bind_tc_ok]
  cases returned with
  | none => trivial
  | some part =>
    dsimp only
    have decoded : Decoded word part := meaning.2
    by_cases zero : part.mantissa = 0#u64
    · rw [if_pos zero]
      have zero_value : part.mantissa.val = 0 := by rw [zero]; rfl
      have zero_word : Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val = 0 := by
        rw [← decoded.exact, partsValue, zero_value]
        simp
      refine ⟨decoded.finite, ?_, ?_⟩
      · rw [SignedArithmetic.zero_value, zero_word]
        simp
      · intro _
        simp only [arithmetic.Integer.ZERO]
    · rw [if_neg zero]
      have nonzero : part.mantissa.val ≠ 0 := by scalar_tac
      have cast_value : (UScalar.hcast .I32 fractional_bits).val = fractional_bits.val := by
        have conversion := UScalar.hcast_inBounds_spec .I32 fractional_bits (by scalar_tac)
        simpa only [lift, spec_ok] using conversion
      obtain ⟨shift, shifted, shift_value⟩ := spec_imp_exists
        (I32.add_spec (x := part.exponent) (y := UScalar.hcast .I32 fractional_bits) (by
          have lower := decoded.lower
          have upper := decoded.upper
          scalar_tac) (by
          have upper := decoded.upper
          scalar_tac))
      have shift_eq : shift.val = part.exponent.val + fractional_bits.val := by
        simpa only [cast_value] using shift_value
      simp only [lift, bind_tc_ok, shifted]
      by_cases negative : shift < 0#i32
      · rw [if_pos negative]
        trivial
      · rw [if_neg negative]
        have nonnegative : 0 ≤ shift.val := by scalar_tac
        obtain ⟨length, length_call, length_value, _, length_upper⟩ := spec_imp_exists
          (bit_length_spec part.mantissa)
        have length_eq : length.val = (part.mantissa.val.log2 + 1 : Nat) := by
          simpa only [if_neg nonzero] using length_value
        have length_positive : 1 ≤ length.val := by omega
        obtain ⟨width, width_call, width_value⟩ := spec_imp_exists
          (I32.add_spec (x := shift) (y := length) (by
            have lower := decoded.lower
            have upper := decoded.upper
            scalar_tac) (by
            have upper := decoded.upper
            scalar_tac))
        have width_eq : width.val = shift.val + length.val := by scalar_tac
        rw [length_call, bind_tc_ok, width_call, bind_tc_ok]
        by_cases refused : width > 256#i32
        · rw [if_pos refused]
          trivial
        · rw [if_neg refused]
          have within : shift.val + length.val ≤ 256 := by scalar_tac
          have shift_small : shift.val < 256 := by omega
          have log_bound : part.mantissa.val < 2^(part.mantissa.val.log2+1) := Nat.lt_log2_self
          have total_bound : part.mantissa.val.log2 + 1 + shift.val.toNat ≤ 256 := by omega
          have fits : part.mantissa.val * 2^shift.val.toNat < 2^256 := by
            calc
              part.mantissa.val * 2^shift.val.toNat <
                  2^(part.mantissa.val.log2+1) * 2^shift.val.toNat :=
                Nat.mul_lt_mul_of_pos_right log_bound (Nat.two_pow_pos _)
              _ = 2^(part.mantissa.val.log2+1+shift.val.toNat) := (pow_add _ _ _).symm
              _ ≤ 2^256 := Nat.pow_le_pow_right (by decide) total_bound
          change pack part.mantissa shift part.negative
            ⦃ result => ScaledMeaning word fractional_bits result ⦄
          obtain ⟨result, packed, correct⟩ := spec_imp_exists
            (pack_spec part.mantissa shift part.negative nonnegative shift_small fits)
          rw [packed, spec_ok]
          cases result with
          | Err _ => trivial
          | Ok output =>
            refine ⟨decoded.finite, ?_, correct.2⟩
            rw [correct.1, ← decoded.exact]
            have positive_identity := scaled_dyadic part.mantissa.val shift.val.toNat
              fractional_bits.val part.exponent.val (by omega)
            push_cast at positive_identity
            by_cases sign : part.negative = true
            · simp only [partsValue, if_pos sign]
              push_cast
              simpa only [neg_div, neg_mul] using congrArg Neg.neg positive_identity
            · simp only [partsValue, if_neg sign]
              push_cast
              exact positive_identity

theorem scaled_small_successful (word : U64) (fractional_bits : U32)
    (fractional_bound : fractional_bits.val < 256) (output : arithmetic.Integer 4#usize)
    (called : scaled_small word fractional_bits = ok (.Ok output)) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧
      (SignedArithmetic.denote output : ℚ) / (2 : ℚ)^fractional_bits.val =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val ∧ Normalized output := by
  have result := scaled_small_spec word fractional_bits fractional_bound
  simpa only [called, spec_ok, ScaledMeaning, SignedArithmetic.Meaning] using result

theorem scaled_small_signed_zeros (fractional_bits : U32) :
    scaled_small 0#u64 fractional_bits = ok (.Ok (arithmetic.Integer.ZERO 4#usize)) ∧
    scaled_small 9223372036854775808#u64 fractional_bits =
      ok (.Ok (arithmetic.Integer.ZERO 4#usize)) := by
  exact ⟨rfl, rfl⟩

private theorem widen_normalized {N : Usize} (O : Usize) (input : arithmetic.Integer N) :
    arithmetic.Integer.widen O input ⦃ returned => SignedArithmetic.Meaning (fun output =>
      SignedArithmetic.denote output = SignedArithmetic.denote input ∧ Normalized output) returned ⦄ := by
  obtain ⟨returned, called, correct⟩ := spec_imp_exists (RegisterProduct.widen_spec O input.magnitude)
  rw [arithmetic.Integer.widen, called, bind_tc_ok]
  cases returned with
  | Err _ => trivial
  | Ok magnitude =>
    obtain ⟨output, signed_call, signed_value, same, canonical⟩ := spec_imp_exists
      (SignedArithmetic.signed_value magnitude input.negative)
    change (do
      let result ← arithmetic.Integer.signed magnitude input.negative
      ok (core.result.Result.Ok result)) ⦃ _ ⦄
    rw [signed_call, bind_tc_ok, spec_ok]
    refine ⟨?_, ?_⟩
    · rw [signed_value]
      change (if input.negative then -(Navier.SourceProofs.Arithmetic.denote magnitude : ℤ)
        else (Navier.SourceProofs.Arithmetic.denote magnitude : ℤ)) =
          (if input.negative then -(Navier.SourceProofs.Arithmetic.denote input.magnitude : ℤ)
        else (Navier.SourceProofs.Arithmetic.denote input.magnitude : ℤ))
      rw [correct.1]
    · intro zero
      apply canonical
      simpa only [same] using zero

theorem scaled_word_spec (word : U64) (fractional_bits : U32)
    (fractional_bound : fractional_bits.val < 256) :
    scaled_word word fractional_bits ⦃ returned => ScaledMeaning word fractional_bits returned ⦄ := by
  obtain ⟨returned, called, correct⟩ := spec_imp_exists (scaled_small_spec word fractional_bits fractional_bound)
  rw [scaled_word, called, bind_tc_ok]
  cases returned with
  | Err _ => trivial
  | Ok input =>
    change arithmetic.Integer.widen 64#usize input ⦃ result => ScaledMeaning word fractional_bits result ⦄
    obtain ⟨result, widened, preserved⟩ := spec_imp_exists (widen_normalized 64#usize input)
    rw [widened, spec_ok]
    cases result with
    | Err _ => trivial
    | Ok output =>
      refine ⟨correct.1, ?_, preserved.2⟩
      simpa only [preserved.1] using correct.2.1

theorem scaled_word_successful (word : U64) (fractional_bits : U32)
    (fractional_bound : fractional_bits.val < 256) (output : arithmetic.Integer 64#usize)
    (called : scaled_word word fractional_bits = ok (.Ok output)) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧
      (SignedArithmetic.denote output : ℚ) / (2 : ℚ)^fractional_bits.val =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val ∧ Normalized output := by
  have result := scaled_word_spec word fractional_bits fractional_bound
  simpa only [called, spec_ok, ScaledMeaning, SignedArithmetic.Meaning] using result

end Navier.FreeSurfaceResponseResidualSource.WordAdmission
