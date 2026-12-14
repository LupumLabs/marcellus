import Navier.Stokes3ViscosityProducerCapture.LimbShift
import Navier.Stokes3ViscosityProducerCapture.LimbProduct

/-! The in-place right shift reads only untouched source digits. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem right_digit (number source offset : Nat) (bounded : offset < 64) :
    number / radix ^ source / 2 ^ offset % radix =
      (number / radix ^ (source + 1) % radix * 2 ^ (64 - offset)) % radix +
        (number / radix ^ source % radix) / 2 ^ offset := by
  have base : radix = 2 ^ offset * 2 ^ (64 - offset) := by
    rw [← pow_add, Nat.add_sub_of_le bounded.le]
  have split := LimbShift.quotient_digit_split (number / radix ^ source)
    (2 ^ offset) (2 ^ (64 - offset)) base
  simpa only [Nat.div_div_eq_div_mul, ← pow_succ] using split

private theorem right_position (number words offset index : Nat) :
    (number / 2 ^ (64 * words + offset)) / radix ^ index =
      number / radix ^ (index + words) / 2 ^ offset := by
  rw [pow_add, pow_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, pow_add]
  congr 1
  change (radix ^ words * 2 ^ offset) * radix ^ index =
    (radix ^ index * radix ^ words) * 2 ^ offset
  ring

private theorem limb_set (words : Words) (index : Usize) (x : U64) (j : Fin 160) :
    limb (words.set index x) j = if index.val = j.val then x else limb words j := by
  simp only [limb, Array.set_val_eq, List.getElem_set]

private def Untouched (original current : Words) (start : Nat) : Prop :=
  ∀ j : Fin 160, start ≤ j.val → limb current j = limb original j

private theorem read_tail (original current : Words) (n index source : Usize)
    (nBound : n.val ≤ 160) (_suffix : ZeroSuffix original n.val)
    (untouched : Untouched original current index.val) (after : index.val ≤ source.val)
    (inside : source < n) :
    ∃ word, Array.index_usize current source = ok word ∧
      word.val = wordsValue original / radix ^ source.val % radix := by
  have within : source.val < (160#usize).val := by scalar_tac
  let j : Fin (160#usize).val := ⟨source.val, within⟩
  refine ⟨limb current j, limb_read current source within, ?_⟩
  rw [untouched j after]
  have digit := LimbShift.value_digit original.val 160 source.val
  have withinNat : source.val < 160 := by scalar_tac
  rw [if_pos withinNat] at digit
  have equal : limb original j = original.val[source.val]! := LimbProduct.limb_eq_getElem! original j
  rw [equal]
  change (original.val[source.val]!).val = value original.val 160 / radix ^ source.val % radix
  exact digit.symm

private theorem absent_tail (original : Words) (n source : Usize)
    (_nBound : n.val ≤ 160) (suffix : ZeroSuffix original n.val) (outside : ¬ source < n) :
    wordsValue original / radix ^ source.val % radix = 0 := by
  rw [wordsValue, LimbShift.value_digit]
  split
  · next inside =>
    let j : Fin 160 := ⟨source.val, inside⟩
    have zero := suffix j (by scalar_tac)
    have equal : original.val[source.val]! = limb original j :=
      (LimbProduct.limb_eq_getElem! original j).symm
    rw [equal, zero]
    rfl
  · rfl

private theorem low_spec (original current : Words) (n index source : Usize) (offset : U32)
    (nBound : n.val ≤ 160) (suffix : ZeroSuffix original n.val)
    (untouched : Untouched original current index.val) (after : index.val ≤ source.val)
    (offsetBound : offset.val < 64) :
    (if source < n then do
      let word ← Array.index_usize current source
      word >>> offset
    else ok 0#u64) ⦃ low =>
      low.val = (wordsValue original / radix ^ source.val % radix) / 2 ^ offset.val ⦄ := by
  by_cases inside : source < n
  · obtain ⟨word, read, digit⟩ := read_tail original current n index source nBound suffix untouched after inside
    obtain ⟨low, shiftCall, shiftValue, _⟩ := spec_imp_exists (U64.ShiftRight_spec word offset offsetBound)
    simp only [if_pos inside, read, bind_tc_ok, shiftCall, spec_ok]
    simpa only [Nat.shiftRight_eq_div_pow, digit] using shiftValue
  · simp only [if_neg inside, spec_ok, absent_tail original n source nBound suffix inside, Nat.zero_div]
    rfl

private theorem high_spec (original current : Words) (n index source : Usize) (offset : U32)
    (nBound : n.val ≤ 160) (suffix : ZeroSuffix original n.val)
    (untouched : Untouched original current index.val) (after : index.val ≤ source.val)
    (offsetBound : offset.val < 64) (sourceBound : source.val ≤ 67109023) :
    (if offset != 0#u32 then do
      let next ← source + 1#usize
      if next < n then do
        let word ← Array.index_usize current next
        let distance ← 64#u32 - offset
        word <<< distance
      else ok 0#u64
    else ok 0#u64) ⦃ high =>
      high.val = if offset.val = 0 then 0 else
        (wordsValue original / radix ^ (source.val + 1) % radix * 2 ^ (64 - offset.val)) % radix ⦄ := by
  by_cases zero : offset = 0#u32
  · simp only [zero, bne_self_eq_false, Bool.false_eq_true, reduceIte, spec_ok]
    rfl
  · have nonzero : offset.val ≠ 0 := by scalar_tac
    obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := source) (y := 1#usize) (by
        have room := Usize.cMax_bound_concrete.1
        scalar_tac))
    have nextVal : next.val = source.val + 1 := by scalar_tac
    simp only [bne_iff_ne, if_pos zero, nextCall, bind_tc_ok, if_neg nonzero]
    by_cases inside : next < n
    · obtain ⟨word, read, digit⟩ := read_tail original current n index next nBound suffix untouched
        (by scalar_tac) inside
      obtain ⟨distance, distanceCall, distanceValue⟩ := spec_imp_exists
        (U32.sub_spec (x := 64#u32) (y := offset) (by scalar_tac))
      have distanceVal : distance.val = 64 - offset.val := by scalar_tac
      obtain ⟨high, shiftCall, shiftValue, _⟩ := spec_imp_exists
        (U64.ShiftLeft_spec word distance (by scalar_tac))
      rw [Nat.shiftLeft_eq] at shiftValue
      have shiftExact : high.val = (word.val * 2 ^ distance.val) % radix := by
        simpa only [U64.size, U64.numBits, radix, UScalarTy.numBits] using shiftValue
      simp only [if_pos inside, read, bind_tc_ok, distanceCall, shiftCall, spec_ok]
      simpa only [distanceVal, digit, nextVal] using shiftExact
    · simp only [if_neg inside, spec_ok]
      have zeroDigit := absent_tail original n next nBound suffix inside
      rw [nextVal] at zeroDigit
      rw [zeroDigit, zero_mul, Nat.zero_mod]
      rfl

/-- The source loop keeps every unprocessed source digit available for later reads. -/
theorem shift_right_loop_spec (original : Words) (words : Usize) (offset : U32) (n : Usize)
    (nBound : n.val ≤ 160) (suffix : ZeroSuffix original n.val)
    (wordBound : words.val ≤ 67108863) (offsetBound : offset.val < 64) :
    shift_right_loop original words offset n 0#usize ⦃ out =>
      wordsValue out = wordsValue original / 2 ^ (64 * words.val + offset.val) ⦄ := by
  let number := wordsValue original
  let target := number / 2 ^ (64 * words.val + offset.val)
  let digit := fun j : Nat => target / radix ^ j % radix
  have loopProof : shift_right_loop original words offset n 0#usize ⦃ (out : Words) =>
      ∀ j : Fin 160, (limb out j).val = digit j.val ⦄ := by
    unfold shift_right_loop
    apply loop.spec_decr_nat
      (measure := fun (s : Words × Usize) => n.val - s.2.val)
      (inv := fun (s : Words × Usize) => s.2.val ≤ n.val ∧
        (∀ j : Fin 160, j.val < s.2.val → (limb s.1 j).val = digit j.val) ∧
        Untouched original s.1 s.2.val)
      (post := fun (out : Words) => ∀ j : Fin 160, (limb out j).val = digit j.val)
      (body := fun (s : Words × Usize) => shift_right_loop.body words offset n s.1 s.2)
      (x := (original, 0#usize))
    · rintro ⟨current, index⟩ ⟨indexBound, processed, untouched⟩
      dsimp only at indexBound processed untouched
      unfold shift_right_loop.body
      by_cases active : index < n
      · have inside : index.val < 160 := by scalar_tac
        obtain ⟨source, sourceCall, sourceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := words) (by
            have room := Usize.cMax_bound_concrete.1
            scalar_tac))
        have sourceVal : source.val = index.val + words.val := by scalar_tac
        obtain ⟨low, lowCall, lowValue⟩ := spec_imp_exists
          (low_spec original current n index source offset nBound suffix untouched (by scalar_tac) offsetBound)
        obtain ⟨high, highCall, highValue⟩ := spec_imp_exists
          (high_spec original current n index source offset nBound suffix untouched (by scalar_tac)
            offsetBound (by scalar_tac))
        let word := low ||| high
        have exactDigit : word.val = digit index.val := by
          dsimp only [digit, target, number, word]
          rw [right_position, ← sourceVal, right_digit _ _ _ offsetBound]
          by_cases zero : offset.val = 0
          · rw [if_pos zero] at highValue
            have highZero : high = 0#u64 := UScalar.eq_of_val_eq highValue
            rw [highZero]
            rw [UScalar.val_or]
            change low.val ||| (0 : Nat) = _
            rw [Nat.or_zero, lowValue, zero]
            simp only [Nat.sub_zero, pow_zero, Nat.div_one]
            have multiple : (wordsValue original / radix ^ (source.val + 1) % radix * 2 ^ 64) % radix = 0 :=
              Nat.mul_mod_left _ _
            rw [multiple, zero_add]
          · rw [if_neg zero] at highValue
            have offsetPositive : 0 < offset.val := by omega
            have joined := LimbShift.joined_shifted_digits
              (number / radix ^ (source.val + 1) % radix)
              (number / radix ^ source.val % radix) (64 - offset.val) high low
              (by omega) (Nat.mod_lt _ (by decide)) highValue (by
                rw [lowValue]
                congr 2
                omega)
            simp only [UScalar.val_or, Nat.or_comm] at joined
            rw [UScalar.val_or, joined, highValue, lowValue]
        have update : Array.update current index word = ok (current.set index word) := by
          obtain ⟨next, call, same⟩ := spec_imp_exists
            (Array.update_spec current index word (by
              change index.val < current.val.length
              rw [current.length_eq]
              exact inside))
          simpa only [same] using call
        dsimp only [word] at update
        obtain ⟨nextIndex, nextCall, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        simp only [if_pos active, sourceCall, bind_tc_ok, lowCall, highCall, lift, update, nextCall, spec_ok]
        refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
        · intro j before
          rw [limb_set]
          by_cases same : index.val = j.val
          · rw [if_pos same]
            simpa only [same] using exactDigit
          · rw [if_neg same]
            exact processed j (by scalar_tac)
        · intro j after
          rw [limb_set, if_neg (by scalar_tac : index.val ≠ j.val)]
          exact untouched j (by scalar_tac)
      · simp only [if_neg active, spec_ok]
        intro j
        by_cases before : j.val < index.val
        · exact processed j before
        · have old := untouched j (by omega)
          have zero := suffix j (by scalar_tac)
          rw [old, zero]
          dsimp only [digit, target, number]
          have small : target < radix ^ j.val := by
            have originalSmall : number < radix ^ n.val := by
              have all := prefix_suffix original n.val 160 nBound le_rfl suffix
              change value original.val 160 < _
              rw [all]
              exact prefix_bound _ _
            have targetLe : target ≤ number := Nat.div_le_self _ _
            have exponent : radix ^ n.val ≤ radix ^ j.val :=
              Nat.pow_le_pow_right (by decide) (by scalar_tac)
            exact targetLe.trans_lt (originalSmall.trans_le exponent)
          rw [Nat.div_eq_of_lt small, Nat.zero_mod]
          rfl
    · refine ⟨by scalar_tac, ?_, ?_⟩
      · intro j before
        change j.val < 0 at before
        omega
      · intro j _; rfl
  obtain ⟨out, call, digits⟩ := spec_imp_exists loopProof
  rw [call, spec_ok]
  have reconstruct := LimbShift.value_reconstruct out.val target 160 (by
    intro j inside
    have read : out.val[j]! = limb out ⟨j, inside⟩ :=
      (LimbProduct.limb_eq_getElem! out ⟨j, inside⟩).symm
    rw [read]
    exact digits ⟨j, inside⟩)
  have fits : target < radix ^ 160 :=
    (Nat.div_le_self _ _).trans_lt (prefix_bound original.val 160)
  exact reconstruct.trans (Nat.mod_eq_of_lt fits)

/-- The complete emitted in-place shift represents division by the physical power of two. -/
theorem shift_right_spec (a : Words) (shift : U32) :
    shift_right a shift ⦃ out => wordsValue out = wordsValue a / 2 ^ shift.val ⦄ := by
  obtain ⟨whole, wholeCall, wholeValue⟩ := spec_imp_exists (U32.div_spec shift (y := 64#u32) (by decide))
  let words := UScalar.cast .Usize whole
  have wordValue : words.val = whole.val := U32.cast_Usize_val_eq whole
  have wholeVal : whole.val = shift.val / 64 := by scalar_tac
  have wordBound : words.val ≤ 67108863 := by
    have upper := shift.hmax
    change shift.val < 2 ^ 32 at upper
    rw [wordValue, wholeVal]
    omega
  obtain ⟨offset, offsetCall, offsetValue⟩ := spec_imp_exists (U32.rem_spec shift (y := 64#u32) (by decide))
  have offsetVal : offset.val = shift.val % 64 := by scalar_tac
  have offsetBound : offset.val < 64 := by omega
  obtain ⟨n, nCall, nMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨out, outCall, outMeaning⟩ := spec_imp_exists
    (shift_right_loop_spec a words offset n nMeaning.1 nMeaning.2.1 wordBound offsetBound)
  dsimp only [words] at outCall
  unfold shift_right
  simp only [wholeCall, lift, bind_tc_ok, offsetCall, nCall, outCall, spec_ok]
  have exponent : 64 * words.val + offset.val = shift.val := by
    rw [wordValue, wholeVal, offsetVal]
    exact Nat.div_add_mod _ _
  rw [exponent] at outMeaning
  exact outMeaning

theorem shift_right_successful (a out : Words) (shift : U32)
    (called : shift_right a shift = ok out) : wordsValue out = wordsValue a / 2 ^ shift.val := by
  have meaning := shift_right_spec a shift
  simpa only [called, spec_ok] using meaning

end Navier.Stokes3ViscosityProducerCapture
