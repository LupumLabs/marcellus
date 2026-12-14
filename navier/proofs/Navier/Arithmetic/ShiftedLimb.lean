import Navier.Arithmetic.Register
import Navier.Word

/-! Output-indexed shifts read the zero-extended integer without discarding its high limbs. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

theorem value_mod_prefix (words : List Std.U64) (count width : Nat) (bound : width ≤ count) :
    value words count % radix ^ width = value words width := by
  induction count with
  | zero =>
    have : width = 0 := by omega
    subst width
    simp [value_zero]
  | succ count ih =>
    by_cases equal : width = count + 1
    · subst width
      exact Nat.mod_eq_of_lt (value_bound _ _)
    · have before : width ≤ count := by omega
      rw [value_succ]
      have split : radix ^ count = radix ^ width * radix ^ (count - width) := by
        rw [← pow_add, Nat.add_sub_of_le before]
      rw [split]
      have multiple : words[count]!.val * (radix ^ width * radix ^ (count - width)) =
          radix ^ width * (words[count]!.val * radix ^ (count - width)) := by ring
      rw [multiple, Nat.add_mul_mod_self_left]
      exact ih before

theorem value_digit (words : List Std.U64) (count index : Nat) :
    value words count / radix ^ index % radix = if index < count then words[index]!.val else 0 := by
  by_cases inside : index < count
  · rw [if_pos inside, ← Nat.mod_mul_right_div_self, ← pow_succ,
      value_mod_prefix _ _ _ (by omega), value_succ, Nat.mul_comm _ (radix ^ index),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (value_bound _ _)]
    simp
  · rw [if_neg inside, Nat.div_eq_of_lt]
    · simp
    · exact lt_of_lt_of_le (value_bound _ _) (Nat.pow_le_pow_right (by decide) (by omega))

theorem quotient_digit_split (number small large : Nat)
    (base : radix = small * large) :
    number / small % radix =
      (number / radix % radix * large) % radix + (number % radix) / small := by
  have swapped : radix = large * small := by simpa [Nat.mul_comm] using base
  have parts := Nat.mod_mul (a := large) (b := small) (x := number / small)
  rw [← swapped, Nat.div_div_eq_div_mul, ← base,
    ← Nat.mod_mul_right_div_self number small large, ← base] at parts
  rw [parts, Nat.mod_mul_mod, swapped, Nat.mul_comm (number / (large * small)) large,
    Nat.mul_mod_mul_left]
  exact Nat.add_comm _ _

theorem shifted_digit_after (number offset index : Nat) (bounded : offset < 64) :
    number * 2 ^ offset / radix ^ index % radix =
      (number / radix ^ index % radix * 2 ^ offset) % radix +
        if index = 0 then 0 else (number / radix ^ (index - 1) % radix) / 2 ^ (64 - offset) := by
  cases index with
  | zero => simp [Nat.mod_mul_mod]
  | succ index =>
    have base : radix = 2 ^ (64 - offset) * 2 ^ offset := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have split : radix ^ (index + 1) = 2 ^ offset * (radix ^ index * 2 ^ (64 - offset)) := by
      rw [pow_succ, base]
      ring
    have quotient : number * 2 ^ offset / radix ^ (index + 1) =
        number / radix ^ index / 2 ^ (64 - offset) := by
      rw [split, Nat.mul_comm number (2 ^ offset), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
        Nat.div_div_eq_div_mul]
    rw [quotient, quotient_digit_split _ _ _ base]
    simp only [Nat.div_div_eq_div_mul, ← pow_succ, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]

theorem shifted_digit_before (number shift output : Nat) (before : output < shift / 64) :
    number * 2 ^ shift / radix ^ output % radix = 0 := by
  have exponent : shift = 64 * (output + 1) + (shift - 64 * (output + 1)) := by
    have : 64 * (output + 1) ≤ shift := by omega
    omega
  have split : 2 ^ shift = radix ^ output * (radix * 2 ^ (shift - 64 * (output + 1))) := by
    conv_lhs => rw [exponent, pow_add, pow_mul, pow_succ]
    exact Nat.mul_assoc _ _ _
  rw [split]
  have rearrange : number * (radix ^ output * (radix * 2 ^ (shift - 64 * (output + 1)))) =
      radix ^ output * (number * 2 ^ (shift - 64 * (output + 1)) * radix) := by ring
  rw [rearrange, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
  exact Nat.mul_mod_left _ _

theorem shifted_digit_offset (number shift output : Nat) (after : shift / 64 ≤ output) :
    number * 2 ^ shift / radix ^ output =
      number * 2 ^ (shift % 64) / radix ^ (output - shift / 64) := by
  have split : 2 ^ shift = radix ^ (shift / 64) * 2 ^ (shift % 64) := by
    rw [radix, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have count : radix ^ output = radix ^ (shift / 64) * radix ^ (output - shift / 64) := by
    rw [← pow_add, Nat.add_sub_of_le after]
  rw [split, count]
  have rearrange : number * (radix ^ (shift / 64) * 2 ^ (shift % 64)) =
      radix ^ (shift / 64) * (number * 2 ^ (shift % 64)) := by ring
  rw [rearrange, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]

private theorem low_limb_spec {N : Std.Usize} (register : reference.Register N)
    (source offset : Std.Usize) (bounded : offset.val < 64) :
    (if source < N then do
      let word ← Array.index_usize register.limbs source
      let low ← word <<< offset
      ok (register, low)
    else ok (register, 0#u64)) ⦃ returned =>
      returned.1 = register ∧ returned.2.val =
        (denote register / radix ^ source.val % radix * 2 ^ offset.val) % radix ⦄ := by
  by_cases inside : source < N
  · have within : source.val < N.val := by simpa using inside
    obtain ⟨word, read, word_value⟩ := spec_imp_exists
      (Array.index_usize_spec register.limbs source (by simpa using within))
    have digit : denote register / radix ^ source.val % radix = word.val := by
      rw [denote, value_digit, if_pos within]
      have in_list : source.val < register.limbs.val.length := by simpa using within
      simp only [getElem!_pos register.limbs.val source.val in_list, word_value]
    obtain ⟨low, shifted, low_value, _⟩ := spec_imp_exists
      (Std.U64.ShiftLeft_spec word offset bounded)
    simp only [if_pos inside, read, bind_tc_ok, shifted, spec_ok, true_and, digit]
    simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
  · have outside : ¬source.val < N.val := by simpa using inside
    simp only [if_neg inside, spec_ok, true_and, denote, value_digit, if_neg outside,
      zero_mul, Nat.zero_mod]
    rfl

theorem joined_shifted_digits (current previous offset : Nat) (low high : Std.U64)
    (bounded : offset < 64) (previous_bound : previous < radix)
    (low_value : low.val = (current * 2 ^ offset) % radix)
    (high_value : high.val = previous / 2 ^ (64 - offset)) :
    (low ||| high).val = low.val + high.val := by
  have base : radix = 2 ^ offset * 2 ^ (64 - offset) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have low_multiple : low.val = 2 ^ offset * (current % 2 ^ (64 - offset)) := by
    rw [low_value, base, Nat.mul_comm current (2 ^ offset), Nat.mul_mod_mul_left]
  have high_small : high.val < 2 ^ offset := by
    rw [high_value]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    simpa only [← base] using previous_bound
  rw [UScalar.val_or, low_multiple]
  exact (Nat.two_pow_add_eq_or_of_lt high_small _).symm

theorem shifted_limb_spec {N : Std.Usize} (register : reference.Register N)
    (shift output : Std.Usize) :
    reference.Register.shifted_limb register shift output ⦃ returned =>
      returned.val = denote register * 2 ^ shift.val / radix ^ output.val % radix ⦄ := by
  obtain ⟨first, divided, first_value⟩ := spec_imp_exists
    (Std.Usize.div_spec shift (y := 64#usize) (by decide))
  have first_nat : first.val = shift.val / 64 := by simpa using first_value
  unfold reference.Register.shifted_limb
  rw [divided, bind_tc_ok]
  by_cases before : output < first
  · rw [if_pos before]
    simp only [spec_ok]
    exact (shifted_digit_before _ _ _ (by scalar_tac)).symm
  · rw [if_neg before]
    obtain ⟨source, subtracted, source_value⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := output) (y := first) (by scalar_tac))
    have source_nat : source.val = output.val - shift.val / 64 := by scalar_tac
    obtain ⟨offset, remainder, offset_value⟩ := spec_imp_exists
      (Std.Usize.rem_spec shift (y := 64#usize) (by decide))
    have offset_nat : offset.val = shift.val % 64 := by simpa using offset_value
    have offset_bound : offset.val < 64 := by omega
    obtain ⟨⟨same, low⟩, lower, same_owner, low_value⟩ := spec_imp_exists
      (low_limb_spec register source offset offset_bound)
    dsimp only at same_owner low_value
    subst same
    rw [subtracted, bind_tc_ok, remainder, bind_tc_ok, lower, bind_tc_ok]
    dsimp! only
    have reference_value : denote register * 2 ^ shift.val / radix ^ output.val % radix =
        low.val + if source.val = 0 then 0
          else (denote register / radix ^ (source.val - 1) % radix) / 2 ^ (64 - offset.val) := by
      rw [shifted_digit_offset _ _ _ (by scalar_tac), ← source_nat, ← offset_nat,
        shifted_digit_after _ _ _ offset_bound, ← low_value]
    rw [reference_value]
    by_cases offset_zero : offset = 0#usize
    · rw [if_pos offset_zero]
      simp only [spec_ok]
      have zero_nat : offset.val = 0 := by scalar_tac
      simp only [zero_nat, Nat.sub_zero]
      split
      · simp
      · rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < radix))]
        simp
    · rw [if_neg offset_zero]
      by_cases source_zero : source = 0#usize
      · rw [if_pos source_zero]
        simp only [spec_ok]
        have zero_nat : source.val = 0 := by scalar_tac
        simp [zero_nat]
      · rw [if_neg source_zero]
        have nonzero_nat : source.val ≠ 0 := by scalar_tac
        rw [if_neg nonzero_nat]
        obtain ⟨previous, decremented, previous_value⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := source) (y := 1#usize) (by scalar_tac))
        have previous_nat : previous.val = source.val - 1 := by scalar_tac
        rw [decremented, bind_tc_ok]
        by_cases inside : previous < N
        · rw [if_pos inside]
          have within : previous.val < N.val := by simpa using inside
          obtain ⟨word, read, word_value⟩ := spec_imp_exists
            (Array.index_usize_spec register.limbs previous (by simpa using within))
          have digit : denote register / radix ^ (source.val - 1) % radix = word.val := by
            rw [← previous_nat, denote, value_digit, if_pos within]
            have in_list : previous.val < register.limbs.val.length := by simpa using within
            simp only [getElem!_pos register.limbs.val previous.val in_list, word_value]
          obtain ⟨distance, difference, distance_value⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := 64#usize) (y := offset) (by scalar_tac))
          have distance_nat : distance.val = 64 - offset.val := by scalar_tac
          obtain ⟨high, shifted, high_value, _⟩ := spec_imp_exists
            (Std.U64.ShiftRight_spec word distance (by scalar_tac))
          have high_nat : high.val = word.val / 2 ^ (64 - offset.val) := by
            simpa [Nat.shiftRight_eq_div_pow, distance_nat] using high_value
          rw [read, bind_tc_ok, difference, bind_tc_ok, shifted]
          simp only [bind_tc_ok, spec_ok, digit]
          rw [joined_shifted_digits _ word.val _ low high offset_bound word.bv.isLt low_value high_nat,
            high_nat]
        · rw [if_neg inside]
          simp only [spec_ok]
          have outside : ¬previous.val < N.val := by simpa using inside
          rw [← previous_nat, denote, value_digit, if_neg outside]
          simp

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.value_mod_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.value_mod_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.value_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.value_digit

/-- info: 'Navier.SourceProofs.Arithmetic.quotient_digit_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.quotient_digit_split

/-- info: 'Navier.SourceProofs.Arithmetic.shifted_digit_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.shifted_digit_after

/-- info: 'Navier.SourceProofs.Arithmetic.shifted_digit_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.shifted_digit_before

/-- info: 'Navier.SourceProofs.Arithmetic.shifted_digit_offset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.shifted_digit_offset

/-- info: 'Navier.SourceProofs.Arithmetic.joined_shifted_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.joined_shifted_digits

/-- info: 'Navier.SourceProofs.Arithmetic.shifted_limb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.shifted_limb_spec
