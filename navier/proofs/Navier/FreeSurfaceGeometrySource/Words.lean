import Navier.FreeSurfaceGeometrySource.Funs
import Mathlib.Tactic

/-! Elementary parser lemmas adapted from `Navier.Word`, checked here against
the newly emitted parser records and function bodies. This module deliberately
does not import the unrelated accumulation/source model closure. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Words

def exponent (word : Std.U64) : Nat := (word.val / 2 ^ 52) % 2 ^ 11

def fraction (word : Std.U64) : Nat := word.val % 2 ^ 52

def magnitude (word : Std.U64) : Nat :=
  if exponent word = 0 then fraction word
  else (2 ^ 52 + fraction word) * 2 ^ (exponent word - 1)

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
    NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits word =
      ok (.Err .Nonfinite) := by
  obtain ⟨shifted, shifted_eq, shifted_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  have exponent_eq : shifted &&& 2047#u64 = 2047#u64 := by
    have exact_value := exponent_value word shifted (by simpa using shifted_value)
    rw [nonfinite] at exact_value
    scalar_tac
  unfold NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits
  rw [shifted_eq, bind_tc_ok]
  simp! only [lift, bind_tc_ok, hidden_bit, fraction_mask, exponent_eq, ↓reduceIte]

theorem from_bits_negative (word : Std.U64)
    (finite : exponent word ≠ 2047) (negative : word.val / 2 ^ 63 ≠ 0)
    (nonzero : exponent word ≠ 0 ∨ fraction word ≠ 0) :
    NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits word =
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
  unfold NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits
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
    NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits word ⦃ returned =>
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
  unfold NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits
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
          NavierFreeSurfaceGeometrySource.binary64.Nonnegative))
      else do
        let previous ← (shifted &&& 2047#u64) - 1#u64
        ok (core.result.Result.Ok (⟨4503599627370496#u64 ||| (word &&& 4503599627370495#u64),
          UScalar.cast .Usize previous⟩ : NavierFreeSurfaceGeometrySource.binary64.Nonnegative))) =
        ok (core.result.Result.Ok (⟨significand, shift⟩ : NavierFreeSurfaceGeometrySource.binary64.Nonnegative) :
          core.result.Result _ NavierFreeSurfaceGeometrySource.binary64.InvalidWord) := by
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

def Decoded (word : Std.U64) (decoded : NavierFreeSurfaceGeometrySource.binary64.Nonnegative) : Prop :=
  Admitted word ∧ decoded.significand.val * 2 ^ decoded.shift.val = magnitude word ∧
    decoded.significand.val < 2 ^ 53 ∧ decoded.shift.val ≤ 2045

theorem from_bits_spec (word : Std.U64) :
    NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits word ⦃ returned =>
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

theorem from_bits_value (word : Std.U64) (decoded : NavierFreeSurfaceGeometrySource.binary64.Nonnegative)
    (actual : NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits word = ok (.Ok decoded)) :
    Decoded word decoded := by
  have specification := from_bits_spec word
  simpa only [actual, spec_ok] using specification

theorem parts_spec (word : Std.U64) (decoded : NavierFreeSurfaceGeometrySource.binary64.Nonnegative)
    (actual : NavierFreeSurfaceGeometrySource.binary64.Nonnegative.from_bits word = ok (.Ok decoded)) :
    NavierFreeSurfaceGeometrySource.binary64.Nonnegative.parts decoded ⦃ returned =>
      returned.1.val * 2 ^ returned.2.val = magnitude word ∧
        returned.1.val < 2 ^ 53 ∧ returned.2.val ≤ 2045 ⦄ := by
  exact (from_bits_value word decoded actual).2

#print axioms from_bits_spec
#print axioms from_bits_value

end Navier.FreeSurfaceGeometrySource.Words
