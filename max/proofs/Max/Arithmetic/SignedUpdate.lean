import Max.Generated.SignedUpdateSource
import Max.Arithmetic.WideMagnitude

/-! Exact signed updates of the extracted 34-limb accumulator. -/

namespace Max.SignedUpdate

open Aeneas Aeneas.Std Result ControlFlow WP Max.CompactBinary64
open Max.WideMagnitude (limbValue)
open MaxSignedUpdateSource.sum

set_option exponentiation.threshold 2200

private abbrev radix : Nat := 2 ^ 64

/-- Capacity of the 34 little-endian limbs in minimum-subnormal units. -/
def capacity : Nat := (2 ^ 64) ^ 34

private def signedMagnitude (magnitude : Nat) (negative : Bool) : Int :=
  if negative then -(magnitude : Int) else magnitude

/-- The exact signed integer stored by a limb buffer. -/
def storedValue (words : Slice U64) (negative : Bool) : Int :=
  signedMagnitude (limbValue words.val) negative

private def bitValue (bit : Bool) : Nat := if bit then 1 else 0

private theorem no_bit : bitValue false = 0 := rfl
private theorem one_bit : bitValue true = 1 := rfl

private theorem bitValue_bound (bit : Bool) : bitValue bit ≤ 1 := by cases bit <;> decide

private theorem fromBool_val (bit : Bool) :
    (core.convert.num.FromU64Bool.from bit).val = bitValue bit := by
  cases bit <;> rfl

private theorem overflowing_add_conserves (x y : U64) :
    let z := core.num.U64.overflowing_add x y
    z.1.val + radix * bitValue z.2 = x.val + y.val := by
  let z := core.num.U64.overflowing_add x y
  change z.1.val + radix * bitValue z.2 = _
  have spec := core.num.U64.overflowing_add_eq x y
  rw [UScalar.size, UScalarTy.U64_numBits_eq] at spec
  change (if x.val + y.val > UScalar.max .U64 then
    z.1.val + radix = x.val + y.val ∧ z.2 = true
    else z.1.val = x.val + y.val ∧ z.2 = false) at spec
  split at spec <;> obtain ⟨value, sign⟩ := spec <;> simp [sign, one_bit, no_bit, value]

private theorem overflowing_sub_conserves (x y : U64) :
    let z := core.num.U64.overflowing_sub x y
    z.1.val + y.val = x.val + radix * bitValue z.2 := by
  let z := core.num.U64.overflowing_sub x y
  change z.1.val + y.val = x.val + radix * bitValue z.2
  have spec := core.num.U64.overflowing_sub_eq x y
  rw [UScalar.size, UScalarTy.U64_numBits_eq] at spec
  change (if x.val < y.val then
    z.1.val + y.val = x.val + radix ∧ z.2 = true
    else z.1.val = x.val - y.val ∧ z.2 = false) at spec
  split at spec
  · obtain ⟨value, sign⟩ := spec
    simpa only [sign, one_bit, Nat.mul_one] using value
  · obtain ⟨value, sign⟩ := spec
    simp only [sign, no_bit, Nat.mul_zero, Nat.add_zero]
    omega

private theorem add_digit (x y : U64) (carry : Bool) :
    let first := core.num.U64.overflowing_add x y
    let second := core.num.U64.overflowing_add first.1 (core.convert.num.FromU64Bool.from carry)
    second.1.val + radix * bitValue (first.2 || second.2) = x.val + y.val + bitValue carry := by
  let first := core.num.U64.overflowing_add x y
  let second := core.num.U64.overflowing_add first.1 (core.convert.num.FromU64Bool.from carry)
  change second.1.val + radix * bitValue (first.2 || second.2) = _
  have firstEq : first.1.val + radix * bitValue first.2 = _ := overflowing_add_conserves x y
  have secondEq : second.1.val + radix * bitValue second.2 = _ :=
    overflowing_add_conserves first.1 (core.convert.num.FromU64Bool.from carry)
  rw [fromBool_val] at secondEq
  have xBound : x.val < radix := U64.lt_succ_max x
  have yBound : y.val < radix := U64.lt_succ_max y
  have carryBound := bitValue_bound carry
  cases firstCarry : first.2 <;> cases secondCarry : second.2 <;>
    simp only [firstCarry, secondCarry, Bool.false_or, Bool.true_or, no_bit, one_bit,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero] at firstEq secondEq ⊢ <;> omega

private theorem subtract_digit (x y : U64) (borrow : Bool) :
    let first := core.num.U64.overflowing_sub x y
    let second := core.num.U64.overflowing_sub first.1 (core.convert.num.FromU64Bool.from borrow)
    second.1.val + y.val + bitValue borrow = x.val + radix * bitValue (first.2 || second.2) := by
  let first := core.num.U64.overflowing_sub x y
  let second := core.num.U64.overflowing_sub first.1 (core.convert.num.FromU64Bool.from borrow)
  change second.1.val + y.val + bitValue borrow = _
  have firstEq : first.1.val + y.val = x.val + radix * bitValue first.2 :=
    overflowing_sub_conserves x y
  have secondEq : second.1.val + (core.convert.num.FromU64Bool.from borrow).val =
      first.1.val + radix * bitValue second.2 :=
    overflowing_sub_conserves first.1 (core.convert.num.FromU64Bool.from borrow)
  rw [fromBool_val] at secondEq
  have yBound : y.val < radix := U64.lt_succ_max y
  have outBound : second.1.val < radix := U64.lt_succ_max second.1
  have borrowBound := bitValue_bound borrow
  cases firstBorrow : first.2 <;> cases secondBorrow : second.2 <;>
    simp only [firstBorrow, secondBorrow, Bool.false_or, Bool.true_or, no_bit, one_bit,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero] at firstEq secondEq ⊢ <;> omega

private theorem limbValue_bound (words : List U64) : limbValue words < radix ^ words.length := by
  induction words with
  | nil => decide
  | cons digit rest ih =>
    have digitBound : digit.val < radix := U64.lt_succ_max digit
    have scale := Nat.mul_le_mul_left radix (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at scale
    change digit.val + radix * limbValue rest < radix ^ (rest.length + 1)
    rw [Nat.pow_succ' (m := radix)]
    exact (Nat.add_lt_add_right digitBound _).trans_le (by simpa only [Nat.add_comm radix] using scale)

private theorem limbValue_set (words : List U64) (digit : U64) (i : Nat) (bound : i < words.length) :
    limbValue (words.set i digit) + radix ^ i * words[i].val = limbValue words + radix ^ i * digit.val := by
  induction words generalizing i with
  | nil => simp at bound
  | cons head rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, limbValue, Nat.pow_zero, Nat.one_mul]
      omega
    | succ i =>
      have scale := congrArg (radix * ·) (ih i (by simpa using bound))
      simp only [List.set_cons_succ, List.getElem_cons_succ, limbValue, Nat.pow_succ' (m := radix),
        Nat.mul_assoc]
      simp only [Nat.mul_add, radix] at scale ⊢
      omega

private theorem limbValue_drop_step (words : List U64) (i : Nat) (bound : i < words.length) :
    limbValue (words.drop i) = words[i].val + radix * limbValue (words.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons bound]
  rfl

private theorem index_execution (words : Slice U64) (i : Usize) (bound : i.val < words.length) :
    Slice.index_usize words i = ok words.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem successor_execution (words : Slice U64) (i : Usize) (bound : i.val < words.length) :
    ∃ next : Usize, (i + 1#usize : Result Usize) = ok next ∧ next.val = i.val + 1 := by
  have fits : i.val + (1#usize : Usize).val ≤ Usize.max := by
    have lengthBound := words.length_ineq
    change i.val + 1 ≤ Usize.max
    change words.length ≤ Usize.max at lengthBound
    omega
  exact spec_imp_exists (Usize.add_spec fits)

private theorem flag_execution (a b : Bool) :
    (if a then ok true else ok b : Result Bool) = ok (a || b) := by
  cases a <;> rfl

-- The unprocessed right suffix and incoming carry start at limb i. The
-- outgoing carry has the weight of one limb beyond the end of the buffer.
private theorem add_loop_execution (left right : Slice U64) (carry : Bool) (i : Usize)
    (same : left.length = right.length) (inBounds : i.val ≤ left.length) :
    ∃ out carryOut, add_words_loop left right carry i = ok (out, carryOut) ∧
      out.length = left.length ∧
      limbValue out.val + radix ^ left.length * bitValue carryOut = limbValue left.val +
        radix ^ i.val * (limbValue (right.val.drop i.val) + bitValue carry) := by
  by_cases bound : i.val < left.length
  · have rightBound : i.val < right.length := same ▸ bound
    obtain ⟨next, nextRun, nextVal⟩ := successor_execution left i bound
    let low := left.val[i.val]
    let rhs := right.val[i.val]
    let first := core.num.U64.overflowing_add low rhs
    let second := core.num.U64.overflowing_add first.1 (core.convert.num.FromU64Bool.from carry)
    let updated := left.set i second.1
    let nextCarry := first.2 || second.2
    have updatedLen : updated.length = left.length := Slice.set_length _ _ _
    obtain ⟨_, updatedRun, rfl⟩ := spec_imp_exists (Slice.update_spec left i second.1 bound)
    have body : add_words_loop.body right left carry i = ok (cont (updated, nextCarry, next)) := by
      simp only [add_words_loop.body, UScalar.lt_equiv, Slice.len_val, bound, rightBound, if_true,
        index_execution _ _ bound, index_execution _ _ rightBound, lift, bind_tc_ok]
      change (do
        let s ← Slice.update left i second.1
        let carry1 ← (if first.2 then ok true else ok second.2)
        let next1 ← i + 1#usize
        ok (cont (s, carry1, next1))) = _
      simp only [updatedRun, flag_execution, nextRun, bind_tc_ok]
      rfl
    have nextIn : next.val ≤ updated.length := by rw [nextVal, updatedLen]; omega
    obtain ⟨out, carryOut, ran, outLen, conserved⟩ :=
      add_loop_execution updated right nextCarry next (updatedLen.trans same) nextIn
    refine ⟨out, carryOut, ?_, outLen.trans updatedLen, ?_⟩
    · change loop _ (left, carry, i) = _
      rw [loop.eq_1]
      simp only [body]
      exact ran
    · have updateEq : limbValue updated.val + radix ^ i.val * low.val = limbValue left.val +
          radix ^ i.val * second.1.val := limbValue_set left.val second.1 i.val bound
      have digitEq : second.1.val + radix * bitValue nextCarry = low.val + rhs.val + bitValue carry :=
        add_digit low rhs carry
      have scaledDigit := congrArg (radix ^ i.val * ·) digitEq
      have rightTail : limbValue (right.val.drop i.val) =
          rhs.val + radix * limbValue (right.val.drop (i.val + 1)) := limbValue_drop_step _ _ rightBound
      rw [updatedLen, nextVal] at conserved
      rw [rightTail]
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one] at scaledDigit conserved ⊢
      omega
  · have atEnd : i.val = left.length := by omega
    have empty : right.val.drop i.val = [] := List.drop_eq_nil_of_le (by rw [atEnd, same])
    refine ⟨left, carry, ?_, rfl, ?_⟩
    · change loop _ (left, carry, i) = _
      rw [loop.eq_1]
      simp [add_words_loop.body, UScalar.lt_equiv, bound]
    · rw [empty]
      simp only [limbValue, Nat.zero_add, atEnd]
termination_by left.length - i.val
decreasing_by rw [Slice.set_length, nextVal]; omega

private theorem subtract_loop_execution (left right : Slice U64) (borrow : Bool) (i : Usize)
    (same : left.length = right.length) (inBounds : i.val ≤ left.length) :
    ∃ out borrowOut, subtract_words_loop left right borrow i = ok (out, borrowOut) ∧
      out.length = left.length ∧
      limbValue out.val + radix ^ i.val * (limbValue (right.val.drop i.val) + bitValue borrow) =
        limbValue left.val + radix ^ left.length * bitValue borrowOut := by
  by_cases bound : i.val < left.length
  · have rightBound : i.val < right.length := same ▸ bound
    obtain ⟨next, nextRun, nextVal⟩ := successor_execution left i bound
    let low := left.val[i.val]
    let rhs := right.val[i.val]
    let first := core.num.U64.overflowing_sub low rhs
    let second := core.num.U64.overflowing_sub first.1 (core.convert.num.FromU64Bool.from borrow)
    let updated := left.set i second.1
    let nextBorrow := first.2 || second.2
    have updatedLen : updated.length = left.length := Slice.set_length _ _ _
    obtain ⟨_, updatedRun, rfl⟩ := spec_imp_exists (Slice.update_spec left i second.1 bound)
    have body : subtract_words_loop.body right left borrow i = ok (cont (updated, nextBorrow, next)) := by
      simp only [subtract_words_loop.body, UScalar.lt_equiv, Slice.len_val, bound, rightBound, if_true,
        index_execution _ _ bound, index_execution _ _ rightBound, lift, bind_tc_ok]
      change (do
        let s ← Slice.update left i second.1
        let borrow1 ← (if first.2 then ok true else ok second.2)
        let next1 ← i + 1#usize
        ok (cont (s, borrow1, next1))) = _
      simp only [updatedRun, flag_execution, nextRun, bind_tc_ok]
      rfl
    have nextIn : next.val ≤ updated.length := by rw [nextVal, updatedLen]; omega
    obtain ⟨out, borrowOut, ran, outLen, conserved⟩ :=
      subtract_loop_execution updated right nextBorrow next (updatedLen.trans same) nextIn
    refine ⟨out, borrowOut, ?_, outLen.trans updatedLen, ?_⟩
    · change loop _ (left, borrow, i) = _
      rw [loop.eq_1]
      simp only [body]
      exact ran
    · have updateEq : limbValue updated.val + radix ^ i.val * low.val = limbValue left.val +
          radix ^ i.val * second.1.val := limbValue_set left.val second.1 i.val bound
      have digitEq : second.1.val + rhs.val + bitValue borrow = low.val + radix * bitValue nextBorrow :=
        subtract_digit low rhs borrow
      have scaledDigit := congrArg (radix ^ i.val * ·) digitEq
      have rightTail : limbValue (right.val.drop i.val) =
          rhs.val + radix * limbValue (right.val.drop (i.val + 1)) := limbValue_drop_step _ _ rightBound
      rw [updatedLen, nextVal] at conserved
      rw [rightTail]
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one] at scaledDigit conserved ⊢
      omega
  · have atEnd : i.val = left.length := by omega
    have empty : right.val.drop i.val = [] := List.drop_eq_nil_of_le (by rw [atEnd, same])
    refine ⟨left, borrow, ?_, rfl, ?_⟩
    · change loop _ (left, borrow, i) = _
      rw [loop.eq_1]
      simp [subtract_words_loop.body, UScalar.lt_equiv, bound]
    · rw [empty]
      simp only [limbValue, Nat.zero_add, atEnd]
termination_by left.length - i.val
decreasing_by rw [Slice.set_length, nextVal]; omega

/-- Unsigned addition reports carry out and writes the modular sum even when
the exact sum exceeds the buffer's capacity. -/
theorem add_words_execution (left right : Slice U64) (same : left.length = right.length) :
    let total := limbValue left.val + limbValue right.val
    let modulus := (2 ^ 64) ^ left.length
    ∃ out, add_words left right = ok ((if total < modulus then some () else none), out) ∧
      out.length = left.length ∧ limbValue out.val = total % modulus := by
  obtain ⟨out, carry, ran, length, conservation⟩ := add_loop_execution left right false 0#usize same (by simp)
  let total := limbValue left.val + limbValue right.val
  let modulus := radix ^ left.length
  have reduced : limbValue out.val + modulus * bitValue carry = total := by
    simpa only [show (0#usize : Usize).val = 0 by rfl, List.drop_zero, no_bit, Nat.add_zero,
      Nat.pow_zero, Nat.one_mul] using conservation
  have outBound : limbValue out.val < modulus := by
    change limbValue out.val < radix ^ left.length
    rw [← length]
    exact limbValue_bound _
  change ∃ out, add_words left right = ok ((if total < modulus then some () else none), out) ∧
    out.length = left.length ∧ limbValue out.val = total % modulus
  cases carry with
  | false =>
    have value : limbValue out.val = total := by simpa only [no_bit, Nat.mul_zero, Nat.add_zero] using reduced
    have fits : total < modulus := value ▸ outBound
    refine ⟨out, ?_, length, ?_⟩
    · simp only [add_words, ran, bind_tc_ok, if_pos fits]
      rfl
    · rw [Nat.mod_eq_of_lt fits]
      exact value
  | true =>
    have value : limbValue out.val + modulus = total := by simpa only [one_bit, Nat.mul_one] using reduced
    have noFit : ¬ total < modulus := by omega
    refine ⟨out, ?_, length, ?_⟩
    · simp only [add_words, ran, bind_tc_ok, if_neg noFit]
      rfl
    · rw [← value, Nat.add_mod_right, Nat.mod_eq_of_lt outBound]

/-- Ordered unsigned subtraction uses all limbs and has no final borrow. -/
theorem subtract_words_execution (left right : Slice U64) (same : left.length = right.length)
    (ordered : limbValue right.val ≤ limbValue left.val) :
    ∃ out, subtract_words left right = ok out ∧ out.length = left.length ∧
      limbValue out.val = limbValue left.val - limbValue right.val := by
  obtain ⟨out, borrow, ran, length, conservation⟩ :=
    subtract_loop_execution left right false 0#usize same (by simp)
  have reduced : limbValue out.val + limbValue right.val = limbValue left.val +
      radix ^ left.length * bitValue borrow := by
    simpa only [show (0#usize : Usize).val = 0 by rfl, List.drop_zero, no_bit, Nat.add_zero,
      Nat.pow_zero, Nat.one_mul] using conservation
  have capacityBound : limbValue out.val < radix ^ left.length := by
    rw [← length]
    exact limbValue_bound _
  have noBorrow : borrow = false := by
    cases borrow
    · rfl
    · rw [one_bit, Nat.mul_one] at reduced
      omega
  refine ⟨out, ?_, length, ?_⟩
  · simp [subtract_words, ran, noBorrow, massert]
  · rw [noBorrow, no_bit, Nat.mul_zero, Nat.add_zero] at reduced
    omega

private theorem magnitude_correspondence (bits : U64) :
    magnitude_words bits = MaxWideMagnitudeSource.sum.magnitude_words bits := by
  have fraction : FRACTION = MaxWideMagnitudeSource.sum.FRACTION := by
    unfold FRACTION MaxWideMagnitudeSource.sum.FRACTION
    rfl
  have hidden : IMPLICIT_BIT = MaxWideMagnitudeSource.sum.IMPLICIT_BIT := by
    unfold IMPLICIT_BIT MaxWideMagnitudeSource.sum.IMPLICIT_BIT
    rfl
  simp only [magnitude_words, MaxWideMagnitudeSource.sum.magnitude_words, fraction, hidden]

private theorem compare_correspondence (left right : Slice U64) :
    greater_magnitude left right = MaxWideMagnitudeSource.sum.greater_magnitude left right := rfl

private theorem copy_execution (dst src : Slice U64) (same : dst.length = src.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU64 dst src = ok src := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 dst src same)
  exact run

private theorem from_slice_to_slice (a : Std.Array U64 34#usize) (words : Slice U64)
    (size : words.length = 34) : (Array.from_slice a words).to_slice = words := by
  apply Subtype.ext
  rw [Array.val_to_slice, Array.from_slice_val _ _ size]

private theorem signedMagnitude_abs (m : Nat) (negative : Bool) :
    (signedMagnitude m negative).natAbs = m := by
  cases negative <;> simp [signedMagnitude]

private theorem signedMagnitude_add (left right : Nat) (negative : Bool) :
    signedMagnitude (left + right) negative =
      signedMagnitude left negative + signedMagnitude right negative := by
  cases negative <;> simp [signedMagnitude, Int.add_comm]

private theorem signedMagnitude_sub {left right : Nat} (ordered : right ≤ left) {negative rhsNegative : Bool}
    (opposite : negative ≠ rhsNegative) :
    signedMagnitude (left - right) negative =
      signedMagnitude left negative + signedMagnitude right rhsNegative := by
  cases negative <;> cases rhsNegative <;> simp [signedMagnitude] at opposite ⊢ <;> omega

/-- A signed update writes the absolute result modulo capacity. The success
status certifies that the stored integer is the exact sum. -/
structure UpdateResult (exact : Int) (status : Option Unit) (words : Slice U64) (negative : Bool) : Prop where
  length : words.length = 34
  status_eq : status = if exact.natAbs < capacity then some () else none
  magnitude : limbValue words.val = exact.natAbs % capacity
  value : status = some () → storedValue words negative = exact

private theorem updateResult_of_magnitude {exact : Int} {magnitude : Nat} {status : Option Unit}
    {words : Slice U64} {negative : Bool} (length : words.length = 34)
    (exactValue : signedMagnitude magnitude negative = exact)
    (statusEq : status = if magnitude < capacity then some () else none)
    (storedMagnitude : limbValue words.val = magnitude % capacity) : UpdateResult exact status words negative := by
  have absolute : exact.natAbs = magnitude := by rw [← exactValue, signedMagnitude_abs]
  refine ⟨length, ?_, ?_, ?_⟩
  · simpa only [absolute] using statusEq
  · simpa only [absolute] using storedMagnitude
  · intro success
    have fits : magnitude < capacity := by
      by_contra! tooLarge
      rw [success, if_neg (Nat.not_lt_of_ge tooLarge)] at statusEq
      contradiction
    unfold storedValue
    rw [storedMagnitude, Nat.mod_eq_of_lt fits, exactValue]

private theorem magnitude_fits (words : Slice U64) (size : words.length = 34) :
    limbValue words.val < capacity := by
  unfold capacity
  rw [← size]
  exact limbValue_bound _

/-- The extracted signed limb update preserves exact sums until the 34-limb
capacity is exceeded. Equal opposite magnitudes retain the original sign. -/
theorem add_signed_words_execution (words : Slice U64) (negative : Bool) (rhs : Slice U64)
    (rhsNegative : Bool) (size : words.length = 34) (rhsSize : rhs.length = 34) :
    ∃ status out sign, add_signed_words words negative rhs rhsNegative = ok (status, out, sign) ∧
      UpdateResult (storedValue words negative + storedValue rhs rhsNegative) status out sign ∧
      sign = if limbValue words.val < limbValue rhs.val then rhsNegative else negative := by
  by_cases sameSign : negative = rhsNegative
  · obtain ⟨out, ran, length, value⟩ := add_words_execution words rhs (size.trans rhsSize.symm)
    let total := limbValue words.val + limbValue rhs.val
    let status := if total < capacity then some () else none
    have ran' : add_words words rhs = ok (status, out) := by
      change add_words words rhs = ok ((if total < capacity then some () else none), out)
      unfold capacity
      rw [← size]
      exact ran
    have value' : limbValue out.val = total % capacity := by simpa only [size, capacity] using value
    have exactValue : signedMagnitude total negative = storedValue words negative + storedValue rhs rhsNegative := by
      simpa only [storedValue, sameSign] using signedMagnitude_add (limbValue words.val) (limbValue rhs.val) negative
    refine ⟨status, out, negative, ?_, updateResult_of_magnitude (length.trans size) exactValue rfl value', ?_⟩
    · simp only [add_signed_words, if_pos sameSign, ran', bind_tc_ok]
      rfl
    · simp [sameSign]
  · have compare := Max.WideMagnitude.greater_magnitude_execution rhs words (rhsSize.trans size.symm)
    rw [← compare_correspondence] at compare
    by_cases swap : limbValue words.val < limbValue rhs.val
    · obtain ⟨out, ran, length, value⟩ :=
        subtract_words_execution rhs words (rhsSize.trans size.symm) swap.le
      have outSize := length.trans rhsSize
      let difference := Array.repeat 34#usize (0#u64 : U64)
      have copyFirst : core.slice.Slice.copy_from_slice core.marker.CopyU64 difference.to_slice rhs = ok rhs := by
        apply copy_execution
        rw [Array.length_to_slice, rhsSize]
        rfl
      have copyFinal := copy_execution words out (size.trans outSize.symm)
      let magnitude := limbValue rhs.val - limbValue words.val
      have fits : magnitude < capacity := lt_of_le_of_lt (Nat.sub_le ..) (magnitude_fits rhs rhsSize)
      have exactValue : signedMagnitude magnitude rhsNegative =
          storedValue words negative + storedValue rhs rhsNegative := by
        rw [Int.add_comm]
        exact signedMagnitude_sub swap.le (Ne.symm sameSign)
      refine ⟨some (), out, rhsNegative, ?_, ?_, (if_pos swap).symm⟩
      · simp only [add_signed_words, if_neg sameSign, compare, swap, decide_true, lift, if_true,
          bind_tc_ok, Array.to_slice_mut]
        change (do
          let s ← core.slice.Slice.copy_from_slice core.marker.CopyU64 difference.to_slice rhs
          let changed ← subtract_words (Array.from_slice difference s).to_slice words
          let out' ← core.slice.Slice.copy_from_slice core.marker.CopyU64 words
            (Array.from_slice (Array.from_slice difference s) changed).to_slice
          ok (some (), out', rhsNegative)) = _
        have rhsRoundTrip := from_slice_to_slice difference rhs rhsSize
        have outRoundTrip := from_slice_to_slice (Array.from_slice difference rhs) out outSize
        simp only [copyFirst, bind_tc_ok, rhsRoundTrip, ran, outRoundTrip, copyFinal]
      · refine updateResult_of_magnitude outSize exactValue (if_pos fits).symm ?_
        rw [Nat.mod_eq_of_lt fits]
        exact value
    · obtain ⟨out, ran, length, value⟩ :=
        subtract_words_execution words rhs (size.trans rhsSize.symm) (Nat.le_of_not_gt swap)
      let magnitude := limbValue words.val - limbValue rhs.val
      have fits : magnitude < capacity := lt_of_le_of_lt (Nat.sub_le ..) (magnitude_fits words size)
      have exactValue : signedMagnitude magnitude negative = storedValue words negative + storedValue rhs rhsNegative :=
        signedMagnitude_sub (Nat.le_of_not_gt swap) sameSign
      refine ⟨some (), out, negative, ?_, ?_, (if_neg swap).symm⟩
      · simp only [add_signed_words, if_neg sameSign, compare, swap, decide_false, Bool.false_eq_true,
          if_false, ran, bind_tc_ok]
      · refine updateResult_of_magnitude (length.trans size) exactValue (if_pos fits).symm ?_
        rw [Nat.mod_eq_of_lt fits]
        exact value

private theorem sign_shift (bits : U64) :
    (⟨bits.bv >>> (63 : Nat)⟩ != (0#u64 : U64)) = isNegative bits := by
  let shifted : U64 := ⟨bits.bv >>> (63 : Nat)⟩
  change (shifted != 0#u64) = isNegative bits
  have shiftedVal : shifted.val = bits.val / 2 ^ 63 := by
    change (bits.bv >>> (63 : Nat)).toNat = bits.bv.toNat / 2 ^ 63
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have significant : shifted.val ≠ 0 ↔ 2 ^ 63 ≤ bits.val := by
    rw [shiftedVal, ← Nat.one_le_iff_ne_zero, Nat.le_div_iff_mul_le (by decide), Nat.one_mul]
  have wordNonzero : shifted ≠ 0#u64 ↔ 2 ^ 63 ≤ bits.val := by
    constructor
    · intro nonzero
      exact significant.mp (fun h => nonzero (UScalar.eq_of_val_eq h))
    · intro sign zero
      exact significant.mpr sign (congrArg UScalar.val zero)
  have signTest : isNegative bits = decide (2 ^ 63 ≤ bits.val) := BitVec.msb_eq_decide bits.bv
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, wordNonzero]
  simp only [signTest, decide_eq_true_eq]

/-- Passing a finite binary64 bit pattern adds its exact represented value,
using the same magnitude packing as the tolerance comparison. -/
theorem add_value_bits_execution (words : Slice U64) (negative : Bool) (bits : U64)
    (size : words.length = 34) (finite : FiniteWord bits) :
    ∃ status out sign, add_value_bits words negative bits = ok (status, out, sign) ∧
      UpdateResult (storedValue words negative + valueUnits bits) status out sign ∧
      sign = if limbValue words.val < (valueUnits bits).natAbs then isNegative bits else negative := by
  obtain ⟨packed, packRun, packedAbs⟩ := Max.WideMagnitude.magnitude_words_execution bits finite
  rw [← magnitude_correspondence] at packRun
  have packedSize : packed.to_slice.length = 34 := by rw [Array.length_to_slice]; rfl
  have packedValue : limbValue packed.to_slice.val = (valueUnits bits).natAbs := by
    simpa only [Array.val_to_slice] using packedAbs
  have packedExact : storedValue packed.to_slice (isNegative bits) = valueUnits bits := by
    rw [storedValue, packedValue]
    cases sign : isNegative bits <;> simp [signedMagnitude, valueUnits, sign]
  have shifted : (bits >>> 63#i32 : Result U64) = ok ⟨bits.bv >>> 63⟩ := rfl
  obtain ⟨status, out, sign, ran, result, signEq⟩ :=
    add_signed_words_execution words negative packed.to_slice (isNegative bits) size packedSize
  rw [packedExact] at result
  rw [packedValue] at signEq
  refine ⟨status, out, sign, ?_, result, signEq⟩
  simpa only [add_value_bits, packRun, shifted, sign_shift, lift, bind_tc_ok] using ran

private theorem finite_word_bound (bits : U64) (finite : FiniteWord bits) :
    (valueUnits bits).natAbs < 2 ^ 2098 := by
  let exponent := (bits.val / 2 ^ 52) % 2 ^ 11
  let fraction := bits.val % 2 ^ 52
  let mantissa := if exponent = 0 then fraction else 2 ^ 52 + fraction
  have codeExponent : magnitudeCode bits / 2 ^ 52 = exponent := by
    rw [magnitudeCode_eq, show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide, Nat.mod_mul_right_div_self]
  have exponentBound : exponent < 2047 := by
    rw [← codeExponent, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)]
    exact finite
  have fractionBound : fraction < 2 ^ 52 := Nat.mod_lt _ (Nat.two_pow_pos 52)
  have mantissaBound : mantissa < 2 ^ 53 := by
    change (if exponent = 0 then fraction else 2 ^ 52 + fraction) < _
    split <;> omega
  have decoded : (valueUnits bits).natAbs = mantissa * 2 ^ (exponent - 1) := natAbs_valueUnits_fields bits
  rw [decoded]
  calc
    mantissa * 2 ^ (exponent - 1) < 2 ^ 53 * 2 ^ (exponent - 1) :=
      Nat.mul_lt_mul_of_pos_right mantissaBound (Nat.two_pow_pos _)
    _ ≤ 2 ^ 53 * 2 ^ 2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ 2098 := (Nat.pow_add 2 53 2045).symm

private theorem three_values_fit {a b c : Int} (ha : a.natAbs < 2 ^ 2098)
    (hb : b.natAbs < 2 ^ 2098) (hc : c.natAbs < 2 ^ 2098) :
    (a + b + c).natAbs < capacity := by
  let bound : Nat := 2 ^ 2098
  calc
    (a + b + c).natAbs ≤ (a + b).natAbs + c.natAbs := Int.natAbs_add_le ..
    _ ≤ a.natAbs + b.natAbs + c.natAbs := Nat.add_le_add_right (Int.natAbs_add_le ..) _
    _ < bound + bound + bound := Nat.add_lt_add (Nat.add_lt_add ha hb) hc
    _ = (1 + 1 + 1) * bound := by simp only [Nat.add_mul, Nat.one_mul]
    _ ≤ 4 * bound := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ 2100 := (Nat.pow_add 2 2 2098).symm
    _ ≤ capacity := by
      unfold capacity
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)

/-- Promotion replays the original high word, low word, and new term into the
empty wide accumulator. All three updates fit its limbs, including inputs
whose combined value will later overflow binary64 rounding. -/
theorem replay_promotion_bits_execution (words : Slice U64) (negative : Bool) (high low value : U64)
    (size : words.length = 34) (empty : limbValue words.val = 0)
    (highFinite : FiniteWord high) (lowFinite : FiniteWord low) (valueFinite : FiniteWord value) :
    ∃ out sign, replay_promotion_bits words negative high low value = ok (some (), out, sign) ∧
      out.length = 34 ∧ storedValue out sign = valueUnits high + valueUnits low + valueUnits value := by
  have zeroValue : storedValue words negative = 0 := by
    rw [storedValue, empty]
    cases negative <;> rfl
  have zeroBound : (0 : Int).natAbs < 2 ^ 2098 := Nat.two_pow_pos _
  have hiBound := finite_word_bound high highFinite
  have lowBound := finite_word_bound low lowFinite
  have valueBound := finite_word_bound value valueFinite
  obtain ⟨firstStatus, first, firstSign, firstRun, firstSpec, _⟩ :=
    add_value_bits_execution words negative high size highFinite
  have firstFits : (storedValue words negative + valueUnits high).natAbs < capacity := by
    rw [zeroValue]
    simpa only [Int.add_zero] using three_values_fit zeroBound hiBound zeroBound
  have firstOk : firstStatus = some () := firstSpec.status_eq.trans (if_pos firstFits)
  have firstValue := firstSpec.value firstOk
  rw [zeroValue, Int.zero_add] at firstValue
  rw [firstOk] at firstRun
  obtain ⟨secondStatus, second, secondSign, secondRun, secondSpec, _⟩ :=
    add_value_bits_execution first firstSign low firstSpec.length lowFinite
  have secondFits : (storedValue first firstSign + valueUnits low).natAbs < capacity := by
    rw [firstValue]
    simpa only [Int.add_zero] using three_values_fit hiBound lowBound zeroBound
  have secondOk : secondStatus = some () := secondSpec.status_eq.trans (if_pos secondFits)
  have secondValue := secondSpec.value secondOk
  rw [firstValue] at secondValue
  rw [secondOk] at secondRun
  obtain ⟨thirdStatus, out, sign, thirdRun, thirdSpec, _⟩ :=
    add_value_bits_execution second secondSign value secondSpec.length valueFinite
  have thirdFits : (storedValue second secondSign + valueUnits value).natAbs < capacity := by
    rw [secondValue]
    exact three_values_fit hiBound lowBound valueBound
  have thirdOk : thirdStatus = some () := thirdSpec.status_eq.trans (if_pos thirdFits)
  have outValue := thirdSpec.value thirdOk
  rw [secondValue] at outValue
  rw [thirdOk] at thirdRun
  refine ⟨out, sign, ?_, thirdSpec.length, outValue⟩
  simp [replay_promotion_bits, firstRun, secondRun, thirdRun, core.option.Option.is_some]

end Max.SignedUpdate

/-- info: 'Max.SignedUpdate.add_words_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SignedUpdate.add_words_execution

/-- info: 'Max.SignedUpdate.subtract_words_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SignedUpdate.subtract_words_execution

/-- info: 'Max.SignedUpdate.add_signed_words_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SignedUpdate.add_signed_words_execution

/-- info: 'Max.SignedUpdate.add_value_bits_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SignedUpdate.add_value_bits_execution

/-- info: 'Max.SignedUpdate.replay_promotion_bits_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SignedUpdate.replay_promotion_bits_execution
