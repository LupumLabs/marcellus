import Max.Generated.WideMagnitudeSource
import Max.Arithmetic.CompactBinary64

/-! Exact magnitude of the 34 limbs produced by the extracted wide tolerance kernel. -/

namespace Max.WideMagnitude

open Aeneas Aeneas.Std Result WP
open Max.CompactBinary64 (FiniteWord magnitudeCode magnitudeCode_eq natAbs_valueUnits_fields valueUnits)
open MaxWideMagnitudeSource.sum (magnitude_words)

/-- Value of a little-endian list of unsigned 64-bit limbs. -/
def limbValue : List U64 → Nat
  | [] => 0
  | head :: tail => head.val + 2 ^ 64 * limbValue tail

private theorem limbValue_zeros (length : Nat) :
    limbValue (List.replicate length (0#u64 : U64)) = 0 := by
  induction length with
  | zero => rfl
  | succ length ih =>
    simp only [List.replicate_succ, limbValue, ih, Nat.mul_zero]
    rfl

private theorem limbValue_adjacent (low high : U64) {place length : Nat}
    (bound : place + 1 < length) :
    limbValue (((List.replicate length 0#u64).set place low).set (place + 1) high) =
      (2 ^ 64) ^ place * (low.val + 2 ^ 64 * high.val) := by
  induction place generalizing length with
  | zero =>
    obtain ⟨rest, rfl⟩ : ∃ rest, length = rest + 2 := ⟨length - 2, by omega⟩
    simp [List.replicate_succ, limbValue, limbValue_zeros]
  | succ place ih =>
    obtain ⟨rest, rfl⟩ : ∃ rest, length = rest + 1 := ⟨length - 1, by omega⟩
    have bound' : place + 1 < rest := by omega
    simp only [List.replicate_succ, List.set_cons_succ, limbValue, show (0#u64 : U64).val = 0 by rfl,
      Nat.zero_add, ih bound', Nat.pow_succ' (n := place), Nat.mul_assoc]

private def exponentWord (word : U64) : Usize :=
  UScalar.cast .Usize ((⟨word.bv >>> 52⟩ : U64) &&& 2047#u64)

private def fractionWord (word : U64) : U64 := word &&& 4503599627370495#u64

private theorem exponentWord_val (word : U64) :
    (exponentWord word).val = (word.val / 2 ^ 52) % 2 ^ 11 := by
  unfold exponentWord
  rw [UScalar.cast_val_eq, UScalar.val_and]
  change (((word.bv >>> 52).toNat &&& (2 ^ 11 - 1)) % 2 ^ System.Platform.numBits) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have fieldBound : (word.val / 2 ^ 52) % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  exact lt_of_lt_of_le fieldBound
    (Nat.pow_le_pow_right (by decide) (le_trans (by decide : 11 ≤ 32) System.Platform.le_numBits))

private theorem exponentWord_lt (word : U64) (finite : FiniteWord word) :
    (exponentWord word).val < 2047 := by
  have codeBound : magnitudeCode word < 2047 * 2 ^ 52 := finite
  have exponentCode : (exponentWord word).val = magnitudeCode word / 2 ^ 52 := by
    rw [exponentWord_val, magnitudeCode_eq, show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide,
      Nat.mod_mul_right_div_self]
  rw [exponentCode, Nat.div_lt_iff_lt_mul (by decide)]
  exact codeBound

private theorem fractionWord_val (word : U64) : (fractionWord word).val = word.val % 2 ^ 52 := by
  rw [fractionWord, UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod word.val 52

private theorem mantissaShift_spec (word : U64) (finite : FiniteWord word) :
    (if exponentWord word = 0#usize then ok (fractionWord word, 0#usize)
    else do
      let hidden ← MaxWideMagnitudeSource.sum.IMPLICIT_BIT
      let mantissa ← lift (fractionWord word ||| hidden)
      let shift ← exponentWord word - 1#usize
      ok (mantissa, shift)) ⦃ parts =>
      parts.1.val * 2 ^ parts.2.val = (valueUnits word).natAbs ∧
      parts.1.val < 2 ^ 53 ∧ parts.2.val < 2046 ⦄ := by
  have hiddenBit : MaxWideMagnitudeSource.sum.IMPLICIT_BIT = ok 4503599627370496#u64 := by
    unfold MaxWideMagnitudeSource.sum.IMPLICIT_BIT
    rfl
  have fractionBound : (fractionWord word).val < 2 ^ 52 := by
    rw [fractionWord_val]
    exact Nat.mod_lt _ (by decide)
  have exponentBound := exponentWord_lt word finite
  have decoded : (valueUnits word).natAbs =
      (if (exponentWord word).val = 0 then (fractionWord word).val
        else 2 ^ 52 + (fractionWord word).val) * 2 ^ ((exponentWord word).val - 1) := by
    rw [natAbs_valueUnits_fields, exponentWord_val, fractionWord_val]
  by_cases zero : exponentWord word = 0#usize
  · have zeroVal : (exponentWord word).val = 0 := congrArg UScalar.val zero
    rw [if_pos zero, spec_ok, decoded, zeroVal]
    exact ⟨rfl, lt_trans fractionBound (by decide), (by decide : 0 < 2046)⟩
  · have nonzero : (exponentWord word).val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    have positive : (1#usize : Usize).val ≤ (exponentWord word).val := Nat.one_le_iff_ne_zero.mpr nonzero
    rw [if_neg zero]
    simp only [hiddenBit, lift, bind_tc_ok]
    step as ⟨shift, shiftVal, _⟩
    change shift.val = (exponentWord word).val - 1 at shiftVal
    have withHidden : (fractionWord word ||| 4503599627370496#u64).val =
        2 ^ 52 + (fractionWord word).val := by
      rw [UScalar.val_or, Nat.or_comm]
      change (2 ^ 52 ||| (fractionWord word).val) = _
      simpa only [Nat.mul_one] using (Nat.two_pow_add_eq_or_of_lt fractionBound 1).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [withHidden, shiftVal, decoded, if_neg nonzero]
    · rw [withHidden]
      omega
    · omega

private theorem shiftedMantissa_lt {mantissa offset : Nat} (mantissaBound : mantissa < 2 ^ 53)
    (offsetBound : offset < 64) : mantissa * 2 ^ offset < 2 ^ 128 := by
  have hm := Nat.mul_lt_mul_of_pos_right mantissaBound (Nat.two_pow_pos offset)
  rw [← Nat.pow_add] at hm
  exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))

private theorem segment_limbs (segment upper : U128) (upperVal : upper.val = segment.val >>> 64) :
    (UScalar.cast .U64 segment).val + 2 ^ 64 * (UScalar.cast .U64 upper).val = segment.val := by
  rw [Nat.shiftRight_eq_div_pow] at upperVal
  have upperBound : upper.val < 2 ^ 64 := by
    rw [upperVal, Nat.div_lt_iff_lt_mul (by decide)]
    exact U128.lt_succ_max segment
  rw [UScalar.cast_val_eq, UScalar.cast_val_mod_pow_of_inBounds_eq .U64 upper upperBound, upperVal]
  exact Nat.mod_add_div ..

/-- Packing a finite binary64 word succeeds and represents its absolute value in units of `2^-1074`. -/
theorem magnitude_words_execution (word : U64) (finite : FiniteWord word) :
    ∃ words : Std.Array U64 34#usize, magnitude_words word = ok words ∧
      limbValue words.val = (valueUnits word).natAbs := by
  refine spec_imp_exists ?_
  have rightShift : (word >>> 52#i32 : Result U64) = ok ⟨word.bv >>> 52⟩ := rfl
  have fractionMask : MaxWideMagnitudeSource.sum.FRACTION = ok 4503599627370495#u64 := by
    unfold MaxWideMagnitudeSource.sum.FRACTION
    rfl
  simp only [MaxWideMagnitudeSource.sum.magnitude_words, rightShift, fractionMask, lift, bind_tc_ok]
  refine spec_bind (mantissaShift_spec word finite) ?_
  rintro ⟨mantissa, shift⟩ ⟨decoded, mantissaBound, shiftBound⟩
  change mantissa.val * 2 ^ shift.val = (valueUnits word).natAbs at decoded
  change mantissa.val < 2 ^ 53 at mantissaBound
  change shift.val < 2046 at shiftBound
  step as ⟨place, placeVal⟩
  change place.val = shift.val / 64 at placeVal
  have placeBound : place.val + 1 < 34 := by omega
  step as ⟨offset, offsetVal⟩
  change offset.val = shift.val % 64 at offsetVal
  have offsetBound : offset.val < 64 := by rw [offsetVal]; exact Nat.mod_lt _ (by decide)
  step as ⟨segment, segmentVal, _⟩
  have segmentExact : segment.val = mantissa.val * 2 ^ offset.val := by
    rw [core.convert.num.FromU128U64.from_val_eq, Nat.shiftLeft_eq, U128.size, U128.numBits,
      UScalarTy.U128_numBits_eq, Nat.mod_eq_of_lt (shiftedMantissa_lt mantissaBound offsetBound)] at segmentVal
    exact segmentVal
  have lowBound : place.val < (Std.Array.repeat 34#usize (0#u64 : U64)).length := by
    change place.val < (Std.Array.repeat 34#usize (0#u64 : U64)).val.length
    rw [Std.Array.repeat_val, List.length_replicate]
    change place.val < 34
    omega
  step as ⟨wordsLow, wordsLowEq⟩
  step as ⟨upper, upperVal, _⟩
  have nextFits : place.val + (1#usize : Usize).val ≤ Usize.max := by
    have maxBound : 34 ≤ Usize.max := by scalar_tac
    change place.val + 1 ≤ Usize.max
    omega
  step as ⟨next, nextVal⟩
  change next.val = place.val + 1 at nextVal
  have highBound : next.val < wordsLow.length := by
    change next.val < wordsLow.val.length
    rw [wordsLow.property, nextVal]
    exact placeBound
  refine spec_mono (Std.Array.update_spec wordsLow next (UScalar.cast .U64 upper) highBound) ?_
  intro words wordsEq
  have arrayLength : (34#usize : Usize).val = 34 := rfl
  rw [wordsEq, wordsLowEq, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.repeat_val, nextVal,
    arrayLength, limbValue_adjacent _ _ placeBound, segment_limbs segment upper upperVal, segmentExact,
    ← decoded, ← Nat.pow_mul, Nat.mul_left_comm, ← Nat.pow_add, placeVal, offsetVal, Nat.div_add_mod]

private theorem limbValue_injective_of_length_eq {left right : List U64}
    (lengthEq : left.length = right.length) (valueEq : limbValue left = limbValue right) :
    left = right := by
  induction left generalizing right with
  | nil => simpa using lengthEq.symm
  | cons low tail ih =>
    cases right with
    | nil => simp at lengthEq
    | cons low' tail' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengthEq
      simp only [limbValue] at valueEq
      have lowBound : low.val < 2 ^ 64 := U64.lt_succ_max low
      have low'Bound : low'.val < 2 ^ 64 := U64.lt_succ_max low'
      have lowEq := congrArg (· % (2 ^ 64)) valueEq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lowBound,
        Nat.mod_eq_of_lt low'Bound] at lowEq
      have sameLow : low = low' := UScalar.eq_of_val_eq lowEq
      subst low'
      have tailEq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2 : Nat) ^ 64) (Nat.add_left_cancel valueEq)
      rw [ih lengthEq tailEq]

private theorem magnitude_words_eq_of_value (word : U64) (finite : FiniteWord word)
    {expected : Std.Array U64 34#usize}
    (decoded : (valueUnits word).natAbs = limbValue expected.val) :
    magnitude_words word = ok expected := by
  obtain ⟨words, execution, magnitude⟩ := magnitude_words_execution word finite
  have lengthEq := words.property.trans expected.property.symm
  have same : words = expected :=
    Subtype.ext (limbValue_injective_of_length_eq lengthEq (magnitude.trans decoded))
  rw [execution, same]

/-- Both zero signs pack to zero and the negative minimum subnormal packs to one unit. -/
theorem magnitude_words_zero_and_subnormal_controls :
    magnitude_words 0#u64 = ok (Std.Array.repeat 34#usize 0#u64) ∧
    magnitude_words 0x8000000000000000#u64 = ok (Std.Array.repeat 34#usize 0#u64) ∧
    magnitude_words 0x8000000000000001#u64 =
      ok (Std.Array.make 34#usize (1#u64 :: List.replicate 33 0#u64)) :=
  ⟨magnitude_words_eq_of_value _ (by unfold FiniteWord; decide) rfl,
    magnitude_words_eq_of_value _ (by unfold FiniteWord; decide) rfl,
    magnitude_words_eq_of_value _ (by unfold FiniteWord; decide) rfl⟩

/-- A twelve-bit shift puts the fraction in the first limb and the implicit bit in the second. -/
theorem magnitude_words_crosses_limb :
    magnitude_words 0x00d0000000000001#u64 =
      ok (Std.Array.make 34#usize (4096#u64 :: 1#u64 :: List.replicate 32 0#u64)) :=
  magnitude_words_eq_of_value _ (by unfold FiniteWord; decide) rfl

end Max.WideMagnitude

/-- info: 'Max.WideMagnitude.magnitude_words_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WideMagnitude.magnitude_words_execution

/-- info: 'Max.WideMagnitude.magnitude_words_zero_and_subnormal_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideMagnitude.magnitude_words_zero_and_subnormal_controls

/-- info: 'Max.WideMagnitude.magnitude_words_crosses_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WideMagnitude.magnitude_words_crosses_limb
