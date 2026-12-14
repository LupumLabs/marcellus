import Max.Arithmetic.WidePacking
import Max.Arithmetic.WideNearest
import Max.Generated.WideRoundSource

/-! Refinement of the extracted integer kernel that emits wide binary64 totals. -/

namespace Max.WideRound

open Aeneas Aeneas.Std Result ControlFlow WP Max.CompactBinary64
open Max.WideMagnitude (limbValue)
open Max.WideNearest
open MaxWideRoundSource.sum (last_nonzero last_nonzero_loop shifted_mantissa round_up round_bits)

private theorem limbValue_append (left right : List U64) :
    limbValue (left ++ right) = limbValue left + 2 ^ (left.length * 64) * limbValue right := by
  induction left with
  | nil => simp [limbValue]
  | cons word words ih =>
    simp only [List.cons_append, List.length_cons, limbValue, ih, Nat.mul_add,
      Nat.add_assoc, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_left_comm, Nat.mul_assoc]

private theorem limbValue_lt (words : List U64) : limbValue words < 2 ^ (words.length * 64) := by
  induction words with
  | nil => decide
  | cons word words ih =>
    have wordBound : word.val < 2 ^ 64 := word.hmax
    have upper := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at upper
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    simp only [limbValue]
    omega

private theorem limbValue_take_succ (words : List U64) (i : Nat) (hi : i < words.length) :
    limbValue (words.take (i + 1)) = limbValue (words.take i) + 2 ^ (i * 64) * words[i].val := by
  rw [List.take_succ_eq_append_getElem hi, limbValue_append, List.length_take, Nat.min_eq_left hi.le]
  simp [limbValue]

private theorem limbValue_take_lt (words : List U64) (i : Nat) (hi : i ≤ words.length) :
    limbValue (words.take i) < 2 ^ (i * 64) := by
  simpa only [List.length_take, Nat.min_eq_left hi] using limbValue_lt (words.take i)

private theorem limbValue_split (words : List U64) (i : Nat) (hi : i ≤ words.length) :
    limbValue words = limbValue (words.take i) + 2 ^ (i * 64) * limbValue (words.drop i) := by
  simpa only [List.take_append_drop, List.length_take, Nat.min_eq_left hi]
    using limbValue_append (words.take i) (words.drop i)

private theorem limbValue_div (words : List U64) (i : Nat) (hi : i ≤ words.length) :
    limbValue words / 2 ^ (i * 64) = limbValue (words.drop i) := by
  conv_lhs => rw [limbValue_split words i hi]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (limbValue_take_lt words i hi),
    Nat.zero_add]

private theorem limbValue_mod (words : List U64) (i : Nat) (hi : i ≤ words.length) :
    limbValue words % 2 ^ (i * 64) = limbValue (words.take i) := by
  conv_lhs => rw [limbValue_split words i hi]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (limbValue_take_lt words i hi)]

private def lastNonzeroResult (words : List U64) (endIndex : Nat) : Option (Usize × U64) → Prop
  | none => limbValue (words.take endIndex) = 0
  | some (i, word) => i.val < endIndex ∧ 0 < word.val ∧
      limbValue (words.take endIndex) = limbValue (words.take i.val) + 2 ^ (i.val * 64) * word.val

private theorem last_nonzero_execution (words : Slice U64) (endIndex : Usize)
    (bound : endIndex.val ≤ words.val.length) :
    last_nonzero words endIndex ⦃ found => lastNonzeroResult words.val endIndex.val found ⦄ := by
  change loop (last_nonzero_loop.body words) endIndex ⦃ found =>
    lastNonzeroResult words.val endIndex.val found ⦄
  rw [loop.eq_1]
  by_cases pos : 0#usize < endIndex
  · have posVal : 0 < endIndex.val := (UScalar.lt_equiv _ _).mp pos
    obtain ⟨i, sub, hi, _⟩ := spec_imp_exists (Usize.sub_spec (x := endIndex) (y := 1#usize) (by simpa))
    change i.val = endIndex.val - 1 at hi
    have iBound : i.val < words.val.length := by omega
    obtain ⟨_, index, rfl⟩ := spec_imp_exists (Slice.index_usize_spec words i iBound)
    have successor : i.val + 1 = endIndex.val := by omega
    have addedLimb := limbValue_take_succ words.val i.val iBound
    rw [successor] at addedLimb
    simp only [last_nonzero_loop.body, pos, if_true, sub, index, bind_tc_ok]
    by_cases wordZero : words.val[i.val] = 0#u64
    · have wordZeroVal : words.val[i.val].val = 0 := congrArg UScalar.val wordZero
      rw [wordZero]
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
      refine spec_mono (last_nonzero_execution words i iBound.le) ?_
      intro found hf
      cases found with
      | none => simpa [lastNonzeroResult, addedLimb, wordZeroVal] using hf
      | some p =>
        rcases p with ⟨place, word⟩
        exact ⟨by have := hf.1; omega, hf.2.1, by simpa [addedLimb, wordZeroVal] using hf.2.2⟩
    · have nz : 0 < words.val[i.val].val := Nat.pos_of_ne_zero (fun h => wordZero (UScalar.eq_of_val_eq h))
      simp [wordZero, lastNonzeroResult, addedLimb, nz, show i.val < endIndex.val by omega]
  · have zero : endIndex.val = 0 := by
      have : ¬ 0 < endIndex.val := fun h => pos ((UScalar.lt_equiv _ _).mpr h)
      omega
    simp [last_nonzero_loop.body, pos, lastNonzeroResult, zero, limbValue]
termination_by endIndex.val
decreasing_by omega

private theorem leading_zeros_val (word : U64) (nonzero : 0 < word.val) :
    (core.num.U64.leading_zeros word).val = 63 - word.val.log2 := by
  have bitNonzero : word.bv ≠ 0 := by
    intro h
    have hz : word.val = 0 := congrArg BitVec.toNat h
    omega
  have logBound : word.val.log2 < 64 := (Nat.log2_lt (Nat.ne_of_gt nonzero)).mpr word.hmax
  unfold core.num.U64.leading_zeros BitVec.leadingZeros
  rw [if_neg bitNonzero]
  simp only [U64.bv_toNat, ← Nat.log2_eq_log_two]
  change (64 - word.val.log2 - 1) % (2 ^ 32) = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem log2_of_top_limb {m low i : Nat} (word : U64)
    (value : m = low + 2 ^ (i * 64) * word.val) (lowBound : low < 2 ^ (i * 64))
    (positive : 0 < word.val) : m.log2 = i * 64 + word.val.log2 := by
  have wordBounds := (Nat.log2_eq_iff (Nat.ne_of_gt positive)).mp (rfl : word.val.log2 = _)
  have lower := Nat.mul_le_mul_left (2 ^ (i * 64)) wordBounds.1
  have nonzero : m ≠ 0 := by
    rw [value]
    have := Nat.mul_pos (Nat.two_pow_pos (i * 64)) positive
    omega
  have upper := Nat.mul_le_mul_left (2 ^ (i * 64)) (Nat.succ_le_of_lt wordBounds.2)
  rw [Nat.mul_succ] at upper
  apply (Nat.log2_eq_iff nonzero).mpr
  rw [Nat.pow_add, Nat.add_assoc, Nat.pow_add, value]
  exact ⟨Nat.le_trans lower (Nat.le_add_left _ _), by omega⟩

private theorem shifted_mantissa_execution (words : Slice U64) (size : words.val.length = 34)
    (shift : Usize) (shiftBound : shift.val < 2046)
    (quotientBound : limbValue words.val / 2 ^ shift.val < 2 ^ 64) :
    shifted_mantissa words shift ⦃ mantissa => mantissa.val = limbValue words.val / 2 ^ shift.val ⦄ := by
  unfold shifted_mantissa
  step as ⟨place, placeVal⟩
  change place.val = shift.val / 64 at placeVal
  step as ⟨offset, offsetVal⟩
  change offset.val = shift.val % 64 at offsetVal
  have offsetBound : offset.val < 64 := by omega
  have placeBound : place.val < words.val.length := by omega
  step as ⟨low, lowEq⟩
  step as ⟨bottom, bottomVal, _⟩
  rw [Nat.shiftRight_eq_div_pow] at bottomVal
  let upper := limbValue (words.val.drop (place.val + 1))
  have shiftSplit : place.val * 64 + offset.val = shift.val := by omega
  have powerSplit : 2 ^ (64 : Nat) = 2 ^ offset.val * 2 ^ (64 - offset.val) := by
    rw [← Nat.pow_add, show offset.val + (64 - offset.val) = 64 by omega]
  have quotient : limbValue words.val / 2 ^ shift.val =
      low.val / 2 ^ offset.val + 2 ^ (64 - offset.val) * upper := by
    conv_lhs =>
      rw [← shiftSplit, Nat.pow_add, ← Nat.div_div_eq_div_mul, limbValue_div _ _ placeBound.le,
        List.drop_eq_getElem_cons placeBound, limbValue]
    change (words.val[place.val].val + 2 ^ 64 * upper) / 2 ^ offset.val = _
    rw [← lowEq, powerSplit, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  simp only [bne_iff_ne]
  by_cases offsetZero : offset = 0#usize
  · rw [if_neg (show ¬ offset ≠ 0#usize from not_ne_iff.mpr offsetZero), spec_ok]
    have offsetZeroVal : offset.val = 0 := congrArg UScalar.val offsetZero
    rw [offsetZeroVal, Nat.sub_zero] at quotient
    rw [quotient] at quotientBound ⊢
    have upperZero : upper = 0 := by
      by_contra! hu
      have := Nat.mul_le_mul_left (2 ^ 64) (show 1 ≤ upper by omega)
      rw [Nat.mul_one] at this
      omega
    simp [bottomVal, offsetZeroVal, upperZero]
  · rw [if_pos offsetZero]
    have nextFits : place.val + (1#usize : Usize).val ≤ Usize.max := by
      have maxBound : 34 ≤ Usize.max := by scalar_tac
      change place.val + 1 ≤ Usize.max
      omega
    step as ⟨next, nextVal⟩
    change next.val = place.val + 1 at nextVal
    have nextBound : next.val < words.val.length := by omega
    step as ⟨high, highEq⟩
    step as ⟨leftShift, leftShiftVal, _⟩
    change leftShift.val = 64 - offset.val at leftShiftVal
    have leftShiftBound : leftShift.val < 64 := by
      have nonzero : offset.val ≠ 0 := fun h => offsetZero (UScalar.eq_of_val_eq h)
      omega
    step as ⟨top, topVal, _⟩
    have shiftedUpperBound : 2 ^ (64 - offset.val) * upper < 2 ^ 64 := by omega
    have upperBound : upper < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) shiftedUpperBound
    have highVal : high.val = upper := by
      suffices h : upper % 2 ^ 64 = high.val by simpa only [Nat.mod_eq_of_lt upperBound] using h.symm
      dsimp only [upper]
      rw [← nextVal, List.drop_eq_getElem_cons nextBound, limbValue, Nat.add_mul_mod_self_left,
        ← highEq]
      exact Nat.mod_eq_of_lt high.hmax
    have topExact : top.val = 2 ^ (64 - offset.val) * upper := by
      rw [Nat.shiftLeft_eq, leftShiftVal, highVal, Nat.mul_comm, U64.size, U64.numBits,
        UScalarTy.U64_numBits_eq] at topVal
      rwa [Nat.mod_eq_of_lt shiftedUpperBound] at topVal
    have bottomBound : bottom.val < 2 ^ (64 - offset.val) := by
      rw [bottomVal, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← powerSplit]
      exact low.hmax
    rw [UScalar.val_or, Nat.or_comm, topExact, ← Nat.two_pow_add_eq_or_of_lt bottomBound,
      bottomVal, quotient, Nat.add_comm]

private theorem guard_remainder (words : List U64) (i offset : Nat)
    (iBound : i < words.length) (offsetBound : offset < 64) :
    limbValue words % 2 ^ (i * 64 + offset + 1) = limbValue (words.take i) + 2 ^ (i * 64) *
      (words[i].val % 2 ^ offset + 2 ^ offset * (words[i].val / 2 ^ offset % 2)) := by
  have divides : (2 : Nat) ^ (offset + 1) ∣ 2 ^ (64 : Nat) := Nat.pow_dvd_pow 2 (by omega)
  have wordRemainder : (words[i].val + 2 ^ 64 * limbValue (words.drop (i + 1))) % 2 ^ (offset + 1) =
      words[i].val % 2 ^ (offset + 1) := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd divides, Nat.zero_mul, Nat.zero_mod,
      Nat.add_zero, Nat.mod_mod]
  rw [Nat.add_assoc, Nat.pow_add, Nat.mod_mul, limbValue_mod _ _ iBound.le,
    limbValue_div _ _ iBound.le, List.drop_eq_getElem_cons iBound, limbValue, wordRemainder,
    Nat.pow_succ, Nat.mod_mul]

private theorem rounding_test {low factor digit mask parity : Nat} (lowBound : low < factor)
    (maskPositive : 0 < mask) :
    let half := factor * mask
    let remainder := low + factor * (digit % mask + mask * (digit / mask % 2))
    (2 * half < 2 * remainder ∨ (2 * remainder = 2 * half ∧ parity = 1)) ↔
      (digit / mask % 2 = 1 ∧ (parity = 1 ∨ digit % mask ≠ 0 ∨ low ≠ 0)) := by
  have factorPositive : 0 < factor := by omega
  have scaled := Nat.mul_le_mul_left factor (Nat.succ_le_of_lt (Nat.mod_lt digit maskPositive))
  rw [Nat.mul_succ] at scaled
  have lowerBound : low + factor * (digit % mask) < factor * mask := by omega
  have lowerZero : low + factor * (digit % mask) = 0 ↔ low = 0 ∧ digit % mask = 0 := by
    simp [Nat.ne_of_gt factorPositive]
  have parityBound := Nat.mod_lt (digit / mask) (by decide : 0 < 2)
  dsimp only
  have splitRemainder : low + factor * (digit % mask + mask * (digit / mask % 2)) =
      low + factor * (digit % mask) + (factor * mask) * (digit / mask % 2) := by
    rw [Nat.mul_add, ← Nat.mul_assoc factor mask, Nat.add_assoc]
  rw [splitRemainder]
  by_cases set : digit / mask % 2 = 1
  · rw [set, Nat.mul_one]
    omega
  · rw [show digit / mask % 2 = 0 by omega, Nat.mul_zero, Nat.add_zero]
    omega

private theorem u64_nonzero (word : U64) : word ≠ 0#u64 ↔ word.val ≠ 0 := by
  change word ≠ 0#u64 ↔ word.val ≠ (0#u64 : U64).val
  exact not_congr ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

private theorem round_up_execution (words : Slice U64) (size : words.val.length = 34)
    (shift : Usize) (positive : 0 < shift.val) (shiftBound : shift.val < 2046) (mantissa : U64) :
    round_up words shift mantissa ⦃ inc => inc = decide (
      2 ^ shift.val < 2 * (limbValue words.val % 2 ^ shift.val) ∨
      (2 * (limbValue words.val % 2 ^ shift.val) = 2 ^ shift.val ∧ mantissa.val % 2 = 1)) ⦄ := by
  unfold round_up
  step as ⟨guard, guardVal, _⟩
  change guard.val = shift.val - 1 at guardVal
  step as ⟨offset, offsetVal⟩
  change offset.val = guard.val % 64 at offsetVal
  have offsetBound : offset.val < 64 := by omega
  step as ⟨mask, maskVal, _⟩
  have exactMask : mask.val = 2 ^ offset.val := by
    have bound : 2 ^ offset.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) offsetBound
    rw [Nat.shiftLeft_eq, Nat.one_mul, U64.size, U64.numBits, UScalarTy.U64_numBits_eq] at maskVal
    rwa [Nat.mod_eq_of_lt bound] at maskVal
  step as ⟨place, placeVal⟩
  change place.val = guard.val / 64 at placeVal
  have placeBound : place.val < words.val.length := by omega
  step as ⟨digit, digitEq⟩
  have shiftSplit : place.val * 64 + offset.val + 1 = shift.val := by omega
  have powerSplit : 2 ^ shift.val = 2 * (2 ^ (place.val * 64) * 2 ^ offset.val) := by
    rw [← shiftSplit, Nat.pow_succ, Nat.pow_add, Nat.mul_comm]
  have rest := guard_remainder words.val place.val offset.val placeBound offsetBound
  rw [shiftSplit, ← digitEq] at rest
  have test := rounding_test (digit := digit.val) (parity := mantissa.val % 2)
    (limbValue_take_lt words.val place.val placeBound.le) (Nat.two_pow_pos offset.val)
  dsimp only at test
  rw [← powerSplit, ← rest] at test
  have guardSet : (digit &&& mask).val ≠ 0 ↔ digit.val / 2 ^ offset.val % 2 = 1 := by
    rw [UScalar.val_and, exactMask, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases set : digit.val / 2 ^ offset.val % 2 = 1 <;> simp [set]
  have oddVal : (mantissa &&& 1#u64).val ≠ 0 ↔ mantissa.val % 2 = 1 := by
    rw [UScalar.val_and]
    change mantissa.val &&& 1 ≠ 0 ↔ _
    rw [Nat.and_one_is_mod]
    omega
  simp only [lift, bind_tc_ok, bne_iff_ne, u64_nonzero, guardSet, oddVal, test]
  by_cases set : digit.val / 2 ^ offset.val % 2 = 1
  · rw [if_pos set]
    by_cases odd : mantissa.val % 2 = 1
    · simp [odd, set]
    · rw [if_neg odd]
      have maskPositive : 0 < mask.val := exactMask.symm ▸ Nat.two_pow_pos _
      step as ⟨below, belowVal, _⟩
      have lowBits : (digit &&& below).val = digit.val % 2 ^ offset.val := by
        rw [UScalar.val_and, belowVal, exactMask]
        exact Nat.and_two_pow_sub_one_eq_mod _ _
      simp only [lowBits]
      by_cases digitSticky : digit.val % 2 ^ offset.val ≠ 0
      · simp [set, odd, digitSticky]
      · rw [if_neg digitSticky]
        refine spec_bind (last_nonzero_execution words place placeBound.le) ?_
        intro found foundSpec
        cases found with
        | none =>
          change limbValue (words.val.take place.val) = 0 at foundSpec
          simp [set, odd, digitSticky, foundSpec]
        | some p =>
          rcases p with ⟨i, word⟩
          have prefixPositive : 0 < limbValue (words.val.take place.val) := by
            rw [foundSpec.2.2]
            exact Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) foundSpec.2.1)
          simp [set, odd, digitSticky, Nat.ne_of_gt prefixPositive]
  · simp [set]

private theorem attach_sign (code : U64) (bound : code.val < 2 ^ 63) (negative : Bool) :
    (if negative then do
      let sign ← 1#u64 <<< 63#i32
      let word ← lift (code ||| sign)
      ok (some word)
    else ok (some code)) ⦃ out => ∃ word : U64, out = some word ∧
      magnitudeCode word = code.val ∧ isNegative word = negative ⦄ := by
  by_cases neg : negative = true
  · have shift : (1#u64 <<< 63#i32 : Result U64) = ok 0x8000000000000000#u64 := rfl
    simp only [neg, if_true, shift, lift, bind_tc_ok, spec_ok]
    let word := code ||| 0x8000000000000000#u64
    have wordVal : word.val = code.val + 2 ^ 63 := by
      unfold word
      rw [UScalar.val_or, Nat.or_comm]
      change 2 ^ (63 : Nat) ||| code.val = code.val + 2 ^ 63
      simpa only [Nat.mul_one, Nat.add_comm] using (Nat.two_pow_add_eq_or_of_lt bound 1).symm
    refine ⟨word, rfl, ?_, ?_⟩
    · rw [magnitudeCode_eq, wordVal, Nat.add_mod_right, Nat.mod_eq_of_lt bound]
    · unfold isNegative
      rw [BitVec.msb_eq_decide, U64.bv_toNat, wordVal]
      change decide (2 ^ (63 : Nat) ≤ code.val + 2 ^ 63) = true
      exact decide_eq_true (Nat.le_add_left _ _)
  · have pos : negative = false := Bool.eq_false_iff.mpr neg
    simp only [pos, Bool.false_eq_true, if_false, spec_ok]
    refine ⟨code, rfl, ?_, ?_⟩
    · rw [magnitudeCode_eq, Nat.mod_eq_of_lt bound]
    · unfold isNegative
      rw [BitVec.msb_eq_decide, U64.bv_toNat]
      change decide (2 ^ (63 : Nat) ≤ code.val) = false
      exact decide_eq_false (not_le_of_gt bound)

/-- Overflow is the only absent result. A present word has the rounded encoding and input sign,
except that zero always has a positive sign. -/
def RoundResult (m : Nat) (negative : Bool) : Option U64 → Prop
  | none => roundCode m = none
  | some word => roundCode m = some (magnitudeCode word) ∧
      isNegative word = (negative && decide (m ≠ 0))

private theorem attach_rounded_sign {m : Nat} (code : U64) (negative : Bool) (nonzero : m ≠ 0)
    (rounded : roundCode m = some code.val) :
    (if negative then do
      let sign ← 1#u64 <<< 63#i32
      let word ← lift (code ||| sign)
      ok (some word)
    else ok (some code)) ⦃ out => RoundResult m negative out ⦄ := by
  have bound : code.val < 2 ^ 63 := lt_trans (roundCode_lt rounded) (by decide)
  refine spec_mono (attach_sign code bound negative) ?_
  rintro _ ⟨word, rfl, magnitude, sign⟩
  exact ⟨magnitude ▸ rounded, by simp [sign, nonzero]⟩

private theorem rounding_increment (code : U64) (inc : Bool) (fits : code.val < U64.max) :
    (if inc then code + 1#u64 else ok code) ⦃ rounded =>
      rounded.val = code.val + (if inc then 1 else 0) ⦄ := by
  by_cases add : inc = true
  · simp only [add, if_true]
    exact U64.add_spec (Nat.succ_le_of_lt fits)
  · have noAdd : inc = false := Bool.eq_false_iff.mpr add
    simp [noAdd]

private theorem round_normal (words : Slice U64) (size : words.val.length = 34) (negative : Bool)
    (shift : Usize) (positive : 0 < shift.val) (shiftBound : shift.val < 2046)
    (shiftLog : shift.val = (limbValue words.val).log2 - 52) :
    (do
      let mantissa ← shifted_mantissa words shift
      let exponent ← lift (UScalar.cast .U64 shift)
      let bias ← exponent <<< 52#i32
      let code ← bias + mantissa
      let inc ← round_up words shift mantissa
      let rounded ← if inc then code + 1#u64 else ok code
      if rounded >= 9218868437227405312#u64 then ok none
      else if negative then do
        let sign ← 1#u64 <<< 63#i32
        let word ← lift (rounded ||| sign)
        ok (some word)
      else ok (some rounded)) ⦃ out => RoundResult (limbValue words.val) negative out ⦄ := by
  let m := limbValue words.val
  have nonzero : m ≠ 0 := by
    intro zero
    rw [show limbValue words.val = m from rfl, zero] at shiftLog
    change shift.val = 0 at shiftLog
    omega
  have mantissaUpper : m / 2 ^ shift.val < 2 ^ 53 := by
    rw [shiftLog]
    exact (quotient_bounds (m := m) (shiftLog ▸ positive)).2
  refine spec_bind (shifted_mantissa_execution words size shift shiftBound
    (lt_trans mantissaUpper (by decide))) ?_
  intro mantissa mantissaVal
  change mantissa.val = m / 2 ^ shift.val at mantissaVal
  have mantissaBound : mantissa.val < 2 ^ 53 := mantissaVal.symm ▸ mantissaUpper
  simp only [lift, bind_tc_ok]
  have castShift : (UScalar.cast .U64 shift).val = shift.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 shift (by change shift.val < 2 ^ 64; omega)
  step as ⟨bias, biasVal, _⟩
  have biasExact : bias.val = shift.val * 2 ^ 52 := by
    rw [Nat.shiftLeft_eq, castShift, U64.size, U64.numBits, UScalarTy.U64_numBits_eq] at biasVal
    rw [Nat.mod_eq_of_lt (by omega : shift.val * 2 ^ 52 < 2 ^ 64)] at biasVal
    exact biasVal
  have maxWord : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have sumFits : bias.val + mantissa.val ≤ U64.max := by rw [biasExact, maxWord]; omega
  step as ⟨code, codeVal⟩
  have codeExact : code.val = shift.val * 2 ^ 52 + m / 2 ^ shift.val := by
    rw [codeVal, biasExact, mantissaVal]
  have incFits : code.val < U64.max := by rw [codeExact, maxWord]; omega
  refine spec_bind (round_up_execution words size shift positive shiftBound mantissa) ?_
  intro inc incVal
  refine spec_bind (rounding_increment code inc incFits) ?_
  intro rounded roundedVal
  have codeModel : roundCode m =
      if rounded.val < 2047 * 2 ^ 52 then some rounded.val else none := by
    rw [roundCode]
    rw [← shiftLog, ← mantissaVal, roundedVal, incVal, codeExact, mantissaVal]
    simp [m]
  have test : rounded ≥ 9218868437227405312#u64 ↔ ¬rounded.val < 2047 * 2 ^ 52 := by
    change (9218868437227405312#u64 : U64) ≤ rounded ↔ _
    rw [UScalar.le_equiv]
    change 2047 * 2 ^ 52 ≤ rounded.val ↔ _
    omega
  by_cases fits : rounded.val < 2047 * 2 ^ 52
  · rw [if_neg (mt test.mp (not_not_intro fits))]
    exact attach_rounded_sign rounded negative nonzero (by rw [codeModel, if_pos fits])
  · rw [if_pos (test.mpr fits), spec_ok, RoundResult, codeModel, if_neg fits]

/-- The captured kernel returns the signed nearest-even encoding or reports binary64 overflow. -/
theorem round_bits_execution (words : Slice U64) (size : words.length = 34) (negative : Bool) :
    round_bits words negative ⦃ out => RoundResult (limbValue words.val) negative out ⦄ := by
  change words.val.length = 34 at size
  unfold round_bits
  refine spec_bind (last_nonzero_execution words (Slice.len words) (by simp)) ?_
  intro found foundSpec
  have full : words.val.take (Slice.len words).val = words.val := by simp
  let m := limbValue words.val
  cases found with
  | none =>
    have zero : m = 0 := by simpa only [lastNonzeroResult, full] using foundSpec
    rw [spec_ok, RoundResult, show limbValue words.val = m from rfl, zero,
      roundCode_of_small (by decide : (0 : Nat) < 2 ^ 53)]
    exact ⟨rfl, by simpa using (rfl : isNegative 0#u64 = false)⟩
  | some p =>
    rcases p with ⟨place, word⟩
    dsimp only
    obtain ⟨placeBound, wordPositive, expanded⟩ := foundSpec
    rw [full] at expanded
    have lenVal : (Slice.len words).val = 34 := size
    have placeFits : place.val < 34 := by omega
    have logBound : word.val.log2 < 64 := (Nat.log2_lt (Nat.ne_of_gt wordPositive)).mpr word.hmax
    have logExact := log2_of_top_limb word expanded
      (limbValue_take_lt words.val place.val (by simpa using placeBound.le)) wordPositive
    have nonzero : m ≠ 0 := by
      change limbValue words.val ≠ 0
      rw [expanded]
      exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) wordPositive))
    have usizeMax : 34 * 64 ≤ Usize.max := by scalar_tac
    have productFits : place.val * (64#usize : Usize).val ≤ Usize.max := by
      change place.val * 64 ≤ Usize.max
      omega
    refine spec_bind (Usize.mul_spec productFits) ?_
    intro base baseVal
    change base.val = place.val * 64 at baseVal
    simp only [lift, bind_tc_ok]
    have leading : (UScalar.cast .Usize (core.num.U64.leading_zeros word)).val = 63 - word.val.log2 := by
      rw [U32.cast_Usize_val_eq, leading_zeros_val word wordPositive]
    have subFits : (UScalar.cast .Usize (core.num.U64.leading_zeros word)).val ≤ (63#usize : Usize).val := by
      rw [leading]
      change 63 - word.val.log2 ≤ 63
      omega
    refine spec_bind (Usize.sub_spec subFits) ?_
    intro high ⟨highVal, _⟩
    change high.val = 63 - (UScalar.cast .Usize (core.num.U64.leading_zeros word)).val at highVal
    have highExact : high.val = word.val.log2 := by rw [highVal, leading]; omega
    have topFits : base.val + high.val ≤ Usize.max := by omega
    refine spec_bind (Usize.add_spec topFits) ?_
    intro top topVal
    have topExact : top.val = m.log2 := by rw [topVal, baseVal, highExact, logExact]
    by_cases small : top ≤ 52#usize
    · rw [if_pos small]
      have topSmall : top.val ≤ 52 := (UScalar.le_equiv _ _).mp small
      have mSmall : m < 2 ^ 53 := (Nat.log2_lt nonzero).mp (by omega)
      have placeZero : place.val = 0 := by omega
      have lowExact : m = word.val := by
        change limbValue words.val = word.val
        rw [expanded, placeZero]
        simp [limbValue]
      exact attach_rounded_sign word negative nonzero (by rw [roundCode_of_small mSmall, lowExact])
    · rw [if_neg small]
      have topLarge : 52 < top.val := by
        have : ¬top.val ≤ 52 := fun h => small ((UScalar.le_equiv _ _).mpr h)
        omega
      have subtractFits : (52#usize : Usize).val ≤ top.val := topLarge.le
      refine spec_bind (Usize.sub_spec subtractFits) ?_
      intro shift ⟨shiftVal, _⟩
      change shift.val = top.val - 52 at shiftVal
      have shiftLog : shift.val = m.log2 - 52 := topExact ▸ shiftVal
      by_cases large : shift ≥ 2046#usize
      · rw [if_pos large, spec_ok, RoundResult]
        exact roundCode_of_large_shift (shiftLog ▸ (UScalar.le_equiv _ _).mp large)
      · rw [if_neg large]
        have shiftBound : shift.val < 2046 := by
          have : ¬2046 ≤ shift.val := fun h => large ((UScalar.le_equiv _ _).mpr h)
          omega
        have shiftPositive : 0 < shift.val := by omega
        simpa only [lift, bind_tc_ok] using
          round_normal words size negative shift shiftPositive shiftBound shiftLog

/-- The extracted kernel reports overflow at and beyond the virtual next-binade midpoint. -/
theorem round_bits_none_iff_overflow (words : Slice U64) (size : words.length = 34) (negative : Bool) :
    round_bits words negative = ok none ↔ overflowMidpoint ≤ limbValue words.val := by
  obtain ⟨out, ran, spec⟩ := spec_imp_exists (round_bits_execution words size negative)
  rw [ran, ← roundCode_eq_none_iff]
  cases out with
  | none => simp [show roundCode (limbValue words.val) = none from spec]
  | some word => simp [show roundCode (limbValue words.val) = some (magnitudeCode word) from spec.1]

/-- Every emitted word is finite and nearest with ties resolved to an even significand. -/
theorem round_bits_nearest_even (words : Slice U64) (size : words.length = 34) (negative : Bool)
    (word : U64) (ran : round_bits words negative = ok (some word)) :
    NearestEven (signedUnits (limbValue words.val) negative) word := by
  have spec := round_bits_execution words size negative
  rw [ran, spec_ok] at spec
  exact roundCode_nearest_even spec.1 spec.2

/-- A zero magnitude emits positive zero for either stored sign. -/
theorem round_bits_zero (words : Slice U64) (negative : Bool) (zero : limbValue words.val = 0) :
    round_bits words negative = ok (some 0#u64) := by
  obtain ⟨found, ran, info⟩ := spec_imp_exists
    (last_nonzero_execution words (Slice.len words) (by simp))
  simp only [round_bits, ran, bind_tc_ok]
  cases found with
  | none => rfl
  | some pair =>
    obtain ⟨place, word⟩ := pair
    obtain ⟨_, positive, expanded⟩ := info
    have product := Nat.mul_pos (Nat.two_pow_pos (place.val * 64)) positive
    simp only [Slice.len_val, Slice.length, List.take_length, zero] at expanded
    omega

end Max.WideRound

/-- info: 'Max.WideRound.round_bits_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WideRound.round_bits_execution

/-- info: 'Max.WideRound.round_bits_none_iff_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideRound.round_bits_none_iff_overflow

/-- info: 'Max.WideRound.round_bits_nearest_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideRound.round_bits_nearest_even

/-- info: 'Max.WideRound.round_bits_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WideRound.round_bits_zero
