import Navier.Accumulation

/-!
Shared stored-word admission and production accumulation in units of `2⁻¹⁰⁷⁴`.
The integer interpretation does not model the live `f64::to_bits` adapter.
-/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory Navier.SourceProofs.Accumulation

namespace Navier.SourceProofs.Word

def exponent (word : Std.U64) : Nat := (word.val / 2 ^ 52) % 2 ^ 11

def fraction (word : Std.U64) : Nat := word.val % 2 ^ 52

def magnitude (word : Std.U64) : Nat :=
  if exponent word = 0 then fraction word
  else (2 ^ 52 + fraction word) * 2 ^ (exponent word - 1)

/-- Contribution reached before the optional high-limb addition. -/
def low_magnitude (word : Std.U64) : Nat :=
  let significand := if exponent word = 0 then fraction word else 2 ^ 52 + fraction word
  let shift := exponent word - 1
  (significand * 2 ^ (shift % 64)) % radix * radix ^ (shift / 64)

def Admitted (word : Std.U64) : Prop :=
  exponent word < 2047 ∧ (word.val / 2 ^ 63 = 0 ∨ exponent word = 0 ∧ fraction word = 0)

theorem exponent_bound (word : Std.U64) : exponent word < 2048 :=
  Nat.mod_lt _ (by decide)

theorem fraction_bound (word : Std.U64) : fraction word < 2 ^ 52 :=
  Nat.mod_lt _ (by decide)

theorem exponent_value (word shifted : Std.U64)
    (shifted_value : shifted.val = word.val >>> 52) :
    (shifted &&& 2047#u64).val = exponent word := by
  simp only [UScalar.val_and, shifted_value, Nat.shiftRight_eq_div_pow]
  change word.val / 2 ^ 52 &&& (2 ^ 11 - 1) = (word.val / 2 ^ 52) % 2 ^ 11
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem fraction_value (word : Std.U64) :
    (word &&& 4503599627370495#u64).val = fraction word := by
  simp only [UScalar.val_and]
  change word.val &&& (2 ^ 52 - 1) = word.val % 2 ^ 52
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem limb_split (significand offset : Nat) (offset_bound : offset ≤ 64) :
    (significand * 2 ^ offset) % radix +
        (significand / 2 ^ (64 - offset)) * radix = significand * 2 ^ offset := by
  have power : 2 ^ offset * 2 ^ (64 - offset) = radix := by
    rw [← pow_add, Nat.add_sub_of_le offset_bound]
  have division : significand * 2 ^ offset / radix = significand / 2 ^ (64 - offset) := by
    rw [← power, Nat.mul_comm (2 ^ offset), Nat.mul_div_mul_right _ _ (Nat.two_pow_pos offset)]
  rw [← division]
  simpa only [Nat.mul_comm] using Nat.mod_add_div (significand * 2 ^ offset) radix

theorem significand_value (word : Std.U64) :
    (4503599627370496#u64 ||| (word &&& 4503599627370495#u64)).val =
      2 ^ 52 + fraction word := by
  simp only [UScalar.val_or, fraction_value]
  change 2 ^ 52 ||| fraction word = 2 ^ 52 + fraction word
  simpa only [Nat.mul_one] using (Nat.two_pow_add_eq_or_of_lt (fraction_bound word) 1).symm

theorem hidden_bit : (1#u64 <<< 52#i32 : Result Std.U64) = ok 4503599627370496#u64 := by
  rfl

theorem fraction_mask : (4503599627370496#u64 - 1#u64 : Result Std.U64) =
    ok 4503599627370495#u64 := by rfl

theorem from_bits_nonfinite (word : Std.U64)
    (nonfinite : exponent word = 2047) :
    NavierSource.binary64.Nonnegative.from_bits word =
      ok (.Err .Nonfinite) := by
  obtain ⟨shifted, shifted_eq, shifted_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  have exponent_eq : shifted &&& 2047#u64 = 2047#u64 := by
    have exact_value := exponent_value word shifted (by simpa using shifted_value)
    rw [nonfinite] at exact_value
    scalar_tac
  unfold NavierSource.binary64.Nonnegative.from_bits
  rw [shifted_eq, bind_tc_ok]
  simp! only [lift, bind_tc_ok, hidden_bit, fraction_mask, exponent_eq, ↓reduceIte]

theorem from_bits_negative (word : Std.U64)
    (finite : exponent word ≠ 2047) (negative : word.val / 2 ^ 63 ≠ 0)
    (nonzero : exponent word ≠ 0 ∨ fraction word ≠ 0) :
    NavierSource.binary64.Nonnegative.from_bits word =
      ok (.Err .Negative) := by
  obtain ⟨shifted, shifted_eq, shifted_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  have exponent_value := exponent_value word shifted (by simpa using shifted_value)
  have finite_eq : shifted &&& 2047#u64 ≠ 2047#u64 := by scalar_tac
  obtain ⟨sign, sign_eq, sign_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  have sign_div : sign.val = word.val / 2 ^ 63 := by
    simpa [Nat.shiftRight_eq_div_pow] using sign_value
  have sign_nonzero : sign ≠ 0#u64 := by scalar_tac
  have sign_flag : (sign != 0#u64) = true := by simp [sign_nonzero]
  unfold NavierSource.binary64.Nonnegative.from_bits
  rw [shifted_eq, bind_tc_ok]
  simp! only [lift, bind_tc_ok, hidden_bit, fraction_mask, if_neg finite_eq,
    sign_eq, sign_flag, ↓reduceIte]
  by_cases exponent_zero : exponent word = 0
  · have exponent_eq : shifted &&& 2047#u64 = 0#u64 := by scalar_tac
    have fraction_value := fraction_value word
    have fraction_ne : word &&& 4503599627370495#u64 ≠ 0#u64 := by
      rcases nonzero with impossible | fraction_ne
      · exact False.elim (impossible exponent_zero)
      · scalar_tac
    have fraction_flag : (word &&& 4503599627370495#u64 != 0#u64) = true := by
      simp [fraction_ne]
    simp! only [exponent_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, fraction_flag]
  · have exponent_ne : shifted &&& 2047#u64 ≠ 0#u64 := by scalar_tac
    have exponent_flag : (shifted &&& 2047#u64 != 0#u64) = true := by simp [exponent_ne]
    simp! only [exponent_flag, ↓reduceIte]

theorem add_word_nonfinite (words : NavierSource.inventory.ScaledInventory)
    (word : Std.U64) (side : NavierSource.inventory.InventorySide) (cell : Std.Usize)
    (nonfinite : exponent word = 2047) :
    NavierSource.inventory.ScaledInventory.add_word words word side cell =
      ok (.Err (.Nonfinite side cell), words) := by
  unfold NavierSource.inventory.ScaledInventory.add_word
  rw [from_bits_nonfinite word nonfinite, bind_tc_ok]

theorem add_word_negative (words : NavierSource.inventory.ScaledInventory)
    (word : Std.U64) (side : NavierSource.inventory.InventorySide) (cell : Std.Usize)
    (finite : exponent word ≠ 2047) (negative : word.val / 2 ^ 63 ≠ 0)
    (nonzero : exponent word ≠ 0 ∨ fraction word ≠ 0) :
    NavierSource.inventory.ScaledInventory.add_word words word side cell =
      ok (.Err (.Negative side cell), words) := by
  unfold NavierSource.inventory.ScaledInventory.add_word
  rw [from_bits_negative word finite negative nonzero, bind_tc_ok]

theorem scaled_limb_split (significand limb offset : Nat) (offset_bound : offset ≤ 64) :
    (significand * 2 ^ offset) % radix * radix ^ limb +
        (significand / 2 ^ (64 - offset)) * radix ^ (limb + 1) =
      significand * 2 ^ (64 * limb + offset) := by
  have scaled := congrArg (fun n => n * radix ^ limb) (limb_split significand offset offset_bound)
  have power : 2 ^ (64 * limb + offset) = radix ^ limb * 2 ^ offset := by
    rw [pow_add, pow_mul]
  rw [power, pow_succ]
  nlinarith only [scaled]

theorem low_magnitude_le (word : Std.U64) : low_magnitude word ≤ magnitude word := by
  let significand := if exponent word = 0 then fraction word else 2 ^ 52 + fraction word
  let shift := exponent word - 1
  have decomposed : 64 * (shift / 64) + shift % 64 = shift := by omega
  have split := scaled_limb_split significand (shift / 64) (shift % 64) (by omega)
  rw [decomposed] at split
  have exact_value : significand * 2 ^ shift = magnitude word := by
    by_cases zero : exponent word = 0 <;> simp [significand, shift, magnitude, zero]
  rw [exact_value] at split
  change (significand * 2 ^ (shift % 64)) % radix * radix ^ (shift / 64) ≤ magnitude word
  omega

theorem parts_ordinary (word exp frac : Std.U64)
    (exp_value : exp.val = exponent word) (frac_value : frac.val = fraction word)
    (finite : exponent word < 2047) :
    ∃ significand shift,
      (if exp = 0#u64 then ok (frac, 0#usize) else do
        let significand ← lift (4503599627370496#u64 ||| frac)
        let previous ← exp - 1#u64
        let shift ← lift (UScalar.cast .Usize previous)
        ok (significand, shift)) = ok (significand, shift) ∧
      significand.val * 2 ^ shift.val = magnitude word ∧ shift.val ≤ 2045 ∧
      significand.val = (if exponent word = 0 then fraction word else 2 ^ 52 + fraction word) ∧
      shift.val = exponent word - 1 := by
  by_cases subnormal : exp = 0#u64
  · have exp_zero : exponent word = 0 := by scalar_tac
    refine ⟨frac, 0#usize, ?_, ?_, by simp, ?_, ?_⟩
    · simp only [if_pos subnormal]
    · simp [magnitude, exp_zero, frac_value]
    · simp [exp_zero, frac_value]
    · simp [exp_zero]
  · have positive : 0 < exp.val := by scalar_tac
    have exp_ne : exponent word ≠ 0 := by omega
    obtain ⟨previous, previous_eq, previous_value⟩ := spec_imp_exists
      (Std.U64.sub_spec (x := exp) (y := 1#u64) (by scalar_tac))
    have cast_value : (UScalar.cast .Usize previous).val = previous.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      scalar_tac
    have significand_value : (4503599627370496#u64 ||| frac).val = 2 ^ 52 + fraction word := by
      simp only [UScalar.val_or, frac_value]
      change 2 ^ 52 ||| fraction word = 2 ^ 52 + fraction word
      simpa only [Nat.mul_one] using (Nat.two_pow_add_eq_or_of_lt (fraction_bound word) 1).symm
    refine ⟨4503599627370496#u64 ||| frac, UScalar.cast .Usize previous, ?_, ?_, ?_, ?_, ?_⟩
    · simp! only [if_neg subnormal, lift, bind_tc_ok, previous_eq]
    · rw [significand_value, cast_value]
      simp only [magnitude, if_neg exp_ne]
      congr 2
      scalar_tac
    · rw [cast_value]
      scalar_tac
    · simpa [exp_ne] using significand_value
    · rw [cast_value]
      scalar_tac

theorem admitted_branch {α : Type} (sign exp frac : Std.U64)
    (domain : sign = 0#u64 ∨ exp = 0#u64 ∧ frac = 0#u64) (refused accepted : α) :
    (if sign != 0#u64 then
      if exp != 0#u64 then refused
      else if frac != 0#u64 then refused else accepted
     else accepted) = accepted := by
  rcases domain with zero | ⟨exp_zero, frac_zero⟩
  · simp [zero]
  · simp [exp_zero, frac_zero]

theorem from_bits_admitted (word : Std.U64) (admitted : Admitted word) :
    NavierSource.binary64.Nonnegative.from_bits word ⦃ returned =>
      ∃ decoded, returned = .Ok decoded ∧
        decoded.significand.val * 2 ^ decoded.shift.val = magnitude word ∧
        decoded.shift.val ≤ 2045 ∧
        decoded.significand.val = (if exponent word = 0 then fraction word else 2 ^ 52 + fraction word) ∧
        decoded.shift.val = exponent word - 1 ⦄ := by
  obtain ⟨finite, domain⟩ := admitted
  obtain ⟨shifted, shifted_eq, shifted_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  have exp_value := exponent_value word shifted (by simpa using shifted_value)
  have finite_eq : shifted &&& 2047#u64 ≠ 2047#u64 := by scalar_tac
  have frac_value := fraction_value word
  obtain ⟨sign, sign_eq, sign_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  have sign_div : sign.val = word.val / 2 ^ 63 := by
    simpa [Nat.shiftRight_eq_div_pow] using sign_value
  obtain ⟨significand, shift, parts_eq, parts_value, shift_bound, significand_exact, shift_exact⟩ :=
    parts_ordinary word (shifted &&& 2047#u64) (word &&& 4503599627370495#u64)
      exp_value frac_value finite
  unfold NavierSource.binary64.Nonnegative.from_bits
  rw [shifted_eq, bind_tc_ok]
  simp! only [lift, bind_tc_ok, hidden_bit, fraction_mask, if_neg finite_eq, sign_eq]
  have fields : sign = 0#u64 ∨ shifted &&& 2047#u64 = 0#u64 ∧
      word &&& 4503599627370495#u64 = 0#u64 := by
    rcases domain with zero | zero
    · left; scalar_tac
    · right; constructor <;> scalar_tac
  rw [admitted_branch sign (shifted &&& 2047#u64) (word &&& 4503599627370495#u64) fields]
  simp only [lift, bind_tc_ok] at parts_eq
  have assembled :
      (if shifted &&& 2047#u64 = 0#u64 then
        ok (core.result.Result.Ok (⟨word &&& 4503599627370495#u64, 0#usize⟩ :
          NavierSource.binary64.Nonnegative))
      else do
        let previous ← (shifted &&& 2047#u64) - 1#u64
        ok (core.result.Result.Ok (⟨4503599627370496#u64 ||| (word &&& 4503599627370495#u64),
          UScalar.cast .Usize previous⟩ : NavierSource.binary64.Nonnegative))) =
        ok (core.result.Result.Ok (⟨significand, shift⟩ : NavierSource.binary64.Nonnegative) :
          core.result.Result _ NavierSource.binary64.InvalidWord) := by
    by_cases subnormal : shifted &&& 2047#u64 = 0#u64
    · rw [if_pos subnormal] at parts_eq ⊢
      cases parts_eq
      rfl
    · rw [if_neg subnormal] at parts_eq ⊢
      obtain ⟨previous, previous_eq, _⟩ := spec_imp_exists
        (Std.U64.sub_spec (x := shifted &&& 2047#u64) (y := 1#u64) (by scalar_tac))
      rw [previous_eq, bind_tc_ok] at parts_eq ⊢
      cases parts_eq
      rfl
  rw [assembled]
  simp only [spec_ok]
  exact ⟨⟨significand, shift⟩, rfl, parts_value, shift_bound, significand_exact, shift_exact⟩

def Decoded (word : Std.U64) (decoded : NavierSource.binary64.Nonnegative) : Prop :=
  Admitted word ∧ decoded.significand.val * 2 ^ decoded.shift.val = magnitude word ∧
    decoded.significand.val < 2 ^ 53 ∧ decoded.shift.val ≤ 2045

theorem from_bits_spec (word : Std.U64) :
    NavierSource.binary64.Nonnegative.from_bits word ⦃ returned =>
      match returned with
      | .Ok decoded => Decoded word decoded
      | .Err .Nonfinite => exponent word = 2047
      | .Err .Negative => exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
          (exponent word ≠ 0 ∨ fraction word ≠ 0) ⦄ := by
  by_cases nonfinite : exponent word = 2047
  · rw [from_bits_nonfinite word nonfinite]
    exact nonfinite
  · have finite : exponent word < 2047 := by have := exponent_bound word; omega
    by_cases domain : word.val / 2 ^ 63 = 0 ∨ exponent word = 0 ∧ fraction word = 0
    · obtain ⟨returned, called, decoded, same, value, shift_bound, significand_exact, _⟩ :=
        spec_imp_exists (from_bits_admitted word ⟨finite, domain⟩)
      rw [same] at called
      rw [called]
      simp only [spec_ok, Decoded]
      refine ⟨⟨finite, domain⟩, value, ?_, shift_bound⟩
      have fraction := fraction_bound word
      rw [significand_exact]
      split_ifs <;> omega
    · have negative : word.val / 2 ^ 63 ≠ 0 := by tauto
      have nonzero : exponent word ≠ 0 ∨ fraction word ≠ 0 := by tauto
      rw [from_bits_negative word nonfinite negative nonzero]
      exact ⟨finite, negative, nonzero⟩

theorem from_bits_value (word : Std.U64) (decoded : NavierSource.binary64.Nonnegative)
    (actual : NavierSource.binary64.Nonnegative.from_bits word = ok (.Ok decoded)) :
    Decoded word decoded := by
  have specification := from_bits_spec word
  simpa only [actual, spec_ok] using specification

theorem parts_spec (word : Std.U64) (decoded : NavierSource.binary64.Nonnegative)
    (actual : NavierSource.binary64.Nonnegative.from_bits word = ok (.Ok decoded)) :
    NavierSource.binary64.Nonnegative.parts decoded ⦃ returned =>
      returned.1.val * 2 ^ returned.2.val = magnitude word ∧
        returned.1.val < 2 ^ 53 ∧ returned.2.val ≤ 2045 ⦄ := by
  exact (from_bits_value word decoded actual).2

/-- Capacity refusal retains exactly the additions reached by the source call. -/
def Accumulated (original : Nat) (word : Std.U64)
    (returned : core.result.Result Unit NavierSource.inventory.InventoryError ×
      NavierSource.inventory.ScaledInventory) : Prop :=
  returned.1 = (if original + magnitude word < radix ^ 33 then .Ok () else .Err .Capacity) ∧
    value returned.2.val 33 =
      (if original + low_magnitude word < radix ^ 33 then original + magnitude word
       else original + low_magnitude word) % radix ^ 33

theorem add_word_spec (words : NavierSource.inventory.ScaledInventory)
    (word : Std.U64) (side : NavierSource.inventory.InventorySide) (cell : Std.Usize)
    (admitted : Admitted word) :
    NavierSource.inventory.ScaledInventory.add_word words word side cell ⦃ returned =>
      Accumulated (value words.val 33) word returned ⦄ := by
  obtain ⟨returned, decoded_eq, decoded, same, parts_value, shift_bound, significand_exact, shift_exact⟩ :=
    spec_imp_exists (from_bits_admitted word admitted)
  rw [same] at decoded_eq
  rcases decoded with ⟨significand, shift⟩
  dsimp only at parts_value shift_bound significand_exact shift_exact
  unfold NavierSource.inventory.ScaledInventory.add_word
  rw [decoded_eq, bind_tc_ok]
  simp! only [NavierSource.binary64.Nonnegative.parts, bind_tc_ok]
  obtain ⟨limb, limb_eq, limb_value⟩ := spec_imp_exists
    (Std.Usize.div_spec shift (y := 64#usize) (by decide))
  obtain ⟨offset, offset_eq, offset_value⟩ := spec_imp_exists
    (Std.Usize.rem_spec shift (y := 64#usize) (by decide))
  have limb_nat : limb.val = shift.val / 64 := by simpa using limb_value
  have offset_nat : offset.val = shift.val % 64 := by simpa using offset_value
  have offset_bound : offset.val < 64 := by omega
  have decomposed : 64 * limb.val + offset.val = shift.val := by omega
  obtain ⟨low, low_eq, low_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftLeft_spec significand offset offset_bound)
  have low_nat : low.val = (significand.val * 2 ^ offset.val) % radix := by
    simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
  have split := scaled_limb_split significand.val limb.val offset.val (by omega)
  rw [decomposed, parts_value] at split
  have lower_value : low.val * radix ^ limb.val = low_magnitude word := by
    simp only [low_magnitude, low_nat, offset_nat, limb_nat, significand_exact, shift_exact]
  have low_le : low_magnitude word ≤ magnitude word := by
    rw [← lower_value, low_nat]
    omega
  by_cases low_capacity : value words.val 33 + low_magnitude word < radix ^ 33
  · obtain ⟨after_low, after_low_eq, after_low_value⟩ :=
      add_limb_bounded words limb low (by rw [lower_value]; exact low_capacity)
    rw [limb_eq, bind_tc_ok, offset_eq, bind_tc_ok, low_eq, bind_tc_ok, after_low_eq, bind_tc_ok]
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    by_cases offset_zero : offset = 0#usize
    · have flag : (offset != 0#usize) = false := by simp [offset_zero]
      simp! only [flag, Bool.false_eq_true, ↓reduceIte, spec_ok, Accumulated, if_pos low_capacity]
      have zero_count : offset.val = 0 := by scalar_tac
      have high_zero : significand.val / 2 ^ (64 - offset.val) = 0 := by
        rw [zero_count]
        exact Nat.div_eq_of_lt significand.bv.isLt
      rw [high_zero, zero_mul, Nat.add_zero, ← low_nat, lower_value] at split
      have capacity : value words.val 33 + magnitude word < radix ^ 33 := by
        rwa [← split]
      rw [if_pos capacity, Nat.mod_eq_of_lt capacity, after_low_value, lower_value, split]
      exact ⟨rfl, rfl⟩
    · have positive : 0 < offset.val := by scalar_tac
      have flag : (offset != 0#usize) = true := by simp [offset_zero]
      simp! only [flag, ↓reduceIte]
      obtain ⟨next, next_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := limb) (y := 1#usize) (by scalar_tac))
      have next_nat : next.val = limb.val + 1 := by scalar_tac
      obtain ⟨inverse, inverse_eq, inverse_value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := 64#usize) (y := offset) (by scalar_tac))
      have inverse_nat : inverse.val = 64 - offset.val := by scalar_tac
      have inverse_bound : inverse.val < 64 := by omega
      obtain ⟨high, high_eq, high_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftRight_spec significand inverse inverse_bound)
      have high_nat : high.val = significand.val / 2 ^ (64 - offset.val) := by
        simpa [Nat.shiftRight_eq_div_pow, inverse_nat] using high_value
      have full_value : value after_low.val 33 + high.val * radix ^ next.val =
          value words.val 33 + magnitude word := by
        rw [after_low_value, high_nat, next_nat, low_nat]
        omega
      obtain ⟨⟨result, returned⟩, returned_eq, returned_value, returned_result⟩ :=
        add_limb_ordinary after_low next high
      rw [full_value] at returned_value returned_result
      rw [next_eq, bind_tc_ok, inverse_eq, bind_tc_ok, high_eq, bind_tc_ok, returned_eq, bind_tc_ok]
      dsimp! only at returned_result returned_value ⊢
      by_cases capacity : value words.val 33 + magnitude word < radix ^ 33
      · rw [if_pos capacity] at returned_result
        subst result
        simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          spec_ok, Accumulated, if_pos capacity, if_pos low_capacity, true_and]
        exact returned_value
      · rw [if_neg capacity] at returned_result
        subst result
        simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          spec_ok, Accumulated, if_neg capacity, if_pos low_capacity]
        exact ⟨rfl, returned_value⟩
  · obtain ⟨returned, returned_eq, returned_value⟩ :=
      add_limb_capacity words limb low (by rw [lower_value]; omega)
    rw [limb_eq, bind_tc_ok, offset_eq, bind_tc_ok, low_eq, bind_tc_ok, returned_eq, bind_tc_ok]
    have capacity : ¬value words.val 33 + magnitude word < radix ^ 33 := by omega
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, spec_ok, Accumulated, if_neg low_capacity, if_neg capacity, true_and]
    exact ⟨rfl, by simpa only [lower_value] using returned_value⟩

theorem add_word_ordinary (words : NavierSource.inventory.ScaledInventory)
    (word : Std.U64) (side : NavierSource.inventory.InventorySide) (cell : Std.Usize)
    (admitted : Admitted word) :
    ∃ returned, NavierSource.inventory.ScaledInventory.add_word words word side cell =
      ok returned ∧ Accumulated (value words.val 33) word returned :=
  spec_imp_exists (add_word_spec words word side cell admitted)

theorem add_word_bounded (words : NavierSource.inventory.ScaledInventory)
    (word : Std.U64) (side : NavierSource.inventory.InventorySide) (cell : Std.Usize)
    (admitted : Admitted word)
    (capacity : value words.val 33 + magnitude word < radix ^ 33) :
    NavierSource.inventory.ScaledInventory.add_word words word side cell ⦃ returned =>
      returned.1 = .Ok () ∧ value returned.2.val 33 = value words.val 33 + magnitude word ⦄ := by
  obtain ⟨returned, actual, facts⟩ := add_word_ordinary words word side cell admitted
  have low_capacity : value words.val 33 + low_magnitude word < radix ^ 33 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (low_magnitude_le word) _) capacity
  rw [actual]
  simpa only [spec_ok, Accumulated, if_pos capacity, if_pos low_capacity,
    Nat.mod_eq_of_lt capacity] using facts

theorem add_word_capacity (words : NavierSource.inventory.ScaledInventory)
    (word : Std.U64) (side : NavierSource.inventory.InventorySide) (cell : Std.Usize)
    (admitted : Admitted word)
    (capacity : radix ^ 33 ≤ value words.val 33 + magnitude word) :
    ∃ returned, NavierSource.inventory.ScaledInventory.add_word words word side cell =
        ok (.Err .Capacity, returned) ∧
      value returned.val 33 =
        (if value words.val 33 + low_magnitude word < radix ^ 33
         then value words.val 33 + magnitude word
         else value words.val 33 + low_magnitude word) % radix ^ 33 := by
  obtain ⟨⟨result, returned⟩, actual, outcome, exact_value⟩ :=
    add_word_ordinary words word side cell admitted
  simp only [if_neg (by omega : ¬value words.val 33 + magnitude word < radix ^ 33)] at outcome
  change result = .Err .Capacity at outcome
  subst result
  exact ⟨returned, actual, exact_value⟩

theorem add_word_bounded_ordinary (words : NavierSource.inventory.ScaledInventory)
    (word : Std.U64) (side : NavierSource.inventory.InventorySide) (cell : Std.Usize)
    (admitted : Admitted word)
    (capacity : value words.val 33 + magnitude word < radix ^ 33) :
    ∃ returned, NavierSource.inventory.ScaledInventory.add_word words word side cell =
        ok (.Ok (), returned) ∧
      value returned.val 33 = value words.val 33 + magnitude word := by
  obtain ⟨⟨result, returned⟩, actual, success, exact_value⟩ :=
    spec_imp_exists (add_word_bounded words word side cell admitted capacity)
  change result = .Ok () at success
  subst result
  exact ⟨returned, actual, exact_value⟩

private theorem two_pow_strict (a b : Nat) (order : a < b) : (2 : Nat) ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) order

private theorem two_pow_mono (a b : Nat) (order : a ≤ b) : (2 : Nat) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) order

theorem magnitude_bound (word : Std.U64) (finite : exponent word < 2047) :
    magnitude word < 2 ^ 2098 := by
  have fraction_lt := fraction_bound word
  unfold magnitude
  split
  · exact Nat.lt_trans fraction_lt (two_pow_strict 52 2098 (by decide))
  · have shift_bound : exponent word - 1 ≤ 2045 := by omega
    have significand_bound : 2 ^ 52 + fraction word < 2 ^ 53 := by omega
    calc
      (2 ^ 52 + fraction word) * 2 ^ (exponent word - 1) <
          2 ^ 53 * 2 ^ (exponent word - 1) :=
        Nat.mul_lt_mul_of_pos_right significand_bound (Nat.two_pow_pos _)
      _ ≤ 2 ^ 53 * 2 ^ 2045 :=
        Nat.mul_le_mul_left _ (two_pow_mono (exponent word - 1) 2045 shift_bound)
      _ = 2 ^ 2098 := by rw [← pow_add]

theorem sum_magnitude_bound (words : List Std.U64)
    (finite : ∀ word ∈ words, exponent word < 2047) :
    (words.map magnitude).sum ≤ words.length * 2 ^ 2098 := by
  induction words with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, Nat.le_refl]
  | cons word rest ih =>
    have head_bound := Nat.le_of_lt (magnitude_bound word (finite word (by simp)))
    have tail_bound := ih (fun w hw => finite w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc
      magnitude word + (rest.map magnitude).sum ≤ 2 ^ 2098 + rest.length * 2 ^ 2098 :=
        Nat.add_le_add head_bound tail_bound
      _ = (rest.length + 1) * 2 ^ 2098 := by rw [Nat.add_mul, one_mul, Nat.add_comm]

theorem sum_fits_capacity (words : List Std.U64)
    (cells : words.length ≤ 64) (finite : ∀ word ∈ words, exponent word < 2047) :
    (words.map magnitude).sum < radix ^ 33 := by
  calc
    (words.map magnitude).sum ≤ words.length * 2 ^ 2098 := sum_magnitude_bound words finite
    _ ≤ 64 * 2 ^ 2098 := Nat.mul_le_mul_right _ cells
    _ = 2 ^ 2104 := by
      have six : (64 : Nat) = 2 ^ 6 := rfl
      rw [six, ← pow_add]
    _ < radix ^ 33 := by
      change 2 ^ 2104 < (2 ^ 64) ^ 33
      rw [← pow_mul]
      exact two_pow_strict 2104 (64 * 33) (by decide)

theorem signed_zeros_admitted :
    Admitted 0#u64 ∧ Admitted 9223372036854775808#u64 ∧
      magnitude 0#u64 = 0 ∧ magnitude 9223372036854775808#u64 = 0 := by
  simp [Admitted, magnitude, exponent, fraction]


theorem add_word_signed_zeros (words : NavierSource.inventory.ScaledInventory)
    (side : NavierSource.inventory.InventorySide) (cell : Std.Usize) :
    NavierSource.inventory.ScaledInventory.add_word words 0#u64 side cell =
        ok (.Ok (), words) ∧
      NavierSource.inventory.ScaledInventory.add_word words 9223372036854775808#u64 side cell =
        ok (.Ok (), words) := by
  constructor <;>
    change (do
      let (result, returned) ← NavierSource.inventory.ScaledInventory.add_limb words 0#usize 0#u64
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | .Continue _ => ok (core.result.Result.Ok (), returned)
      | .Break residual => do
        let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame NavierSource.inventory.InventoryError) residual
        ok (error, returned)) = ok (.Ok (), words)
  all_goals simp! only [add_limb_zero, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem decoded_signed_zeros :
    NavierSource.binary64.Nonnegative.from_bits 0#u64 = ok (.Ok ⟨0#u64, 0#usize⟩) ∧
    NavierSource.binary64.Nonnegative.from_bits 9223372036854775808#u64 = ok (.Ok ⟨0#u64, 0#usize⟩) := by
  exact ⟨rfl, rfl⟩

theorem decoded_maximum :
    ∃ decoded, NavierSource.binary64.Nonnegative.from_bits 9218868437227405311#u64 = ok (.Ok decoded) ∧
      decoded.significand.val = 9007199254740991 ∧ decoded.shift.val = 2045 := by
  obtain ⟨returned, called, decoded, same, _, _, significand, shift⟩ := spec_imp_exists
    (from_bits_admitted 9218868437227405311#u64 (by norm_num [Admitted, exponent, fraction]))
  rw [same] at called
  norm_num [exponent, fraction] at significand shift
  exact ⟨decoded, called, significand, shift⟩

theorem decoded_negative_nan :
    NavierSource.binary64.Nonnegative.from_bits 18444492273895866368#u64 = ok (.Err .Nonfinite) := rfl

end Navier.SourceProofs.Word

/-- info: 'Navier.SourceProofs.Word.exponent_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.exponent_bound

/-- info: 'Navier.SourceProofs.Word.fraction_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.fraction_bound

/-- info: 'Navier.SourceProofs.Word.exponent_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.exponent_value

/-- info: 'Navier.SourceProofs.Word.fraction_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.fraction_value

/-- info: 'Navier.SourceProofs.Word.limb_split' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.limb_split

/-- info: 'Navier.SourceProofs.Word.significand_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.significand_value

/-- info: 'Navier.SourceProofs.Word.hidden_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.hidden_bit

/-- info: 'Navier.SourceProofs.Word.fraction_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.fraction_mask

/-- info: 'Navier.SourceProofs.Word.add_word_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_nonfinite

/-- info: 'Navier.SourceProofs.Word.add_word_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_negative

/-- info: 'Navier.SourceProofs.Word.scaled_limb_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.scaled_limb_split

/-- info: 'Navier.SourceProofs.Word.low_magnitude_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.low_magnitude_le

/-- info: 'Navier.SourceProofs.Word.parts_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.parts_ordinary

/-- info: 'Navier.SourceProofs.Word.admitted_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.admitted_branch

/-- info: 'Navier.SourceProofs.Word.add_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_spec

/-- info: 'Navier.SourceProofs.Word.add_word_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_ordinary

/-- info: 'Navier.SourceProofs.Word.add_word_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_bounded

/-- info: 'Navier.SourceProofs.Word.add_word_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_capacity

/-- info: 'Navier.SourceProofs.Word.add_word_bounded_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_bounded_ordinary

/-- info: 'Navier.SourceProofs.Word.magnitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.magnitude_bound

/-- info: 'Navier.SourceProofs.Word.sum_magnitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.sum_magnitude_bound

/-- info: 'Navier.SourceProofs.Word.sum_fits_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.sum_fits_capacity

/-- info: 'Navier.SourceProofs.Word.signed_zeros_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.signed_zeros_admitted

/-- info: 'Navier.SourceProofs.Word.add_word_signed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.add_word_signed_zeros

/-- info: 'Navier.SourceProofs.Word.from_bits_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.from_bits_nonfinite

/-- info: 'Navier.SourceProofs.Word.from_bits_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.from_bits_negative

/-- info: 'Navier.SourceProofs.Word.from_bits_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.from_bits_admitted

/-- info: 'Navier.SourceProofs.Word.Decoded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.Decoded

/-- info: 'Navier.SourceProofs.Word.from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.from_bits_spec

/-- info: 'Navier.SourceProofs.Word.from_bits_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.from_bits_value

/-- info: 'Navier.SourceProofs.Word.parts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.parts_spec

/-- info: 'Navier.SourceProofs.Word.decoded_signed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.decoded_signed_zeros

/-- info: 'Navier.SourceProofs.Word.decoded_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.decoded_maximum

/-- info: 'Navier.SourceProofs.Word.decoded_negative_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Word.decoded_negative_nan
