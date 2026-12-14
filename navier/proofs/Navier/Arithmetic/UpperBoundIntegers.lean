import Navier.Arithmetic.UpperBoundWrappers
import Mathlib.Data.Nat.Log

/-! Exact small integers used by the native tent ratios. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.UpperBoundIntegers

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

private theorem packed_word (exponent fraction : Nat) (exponent_bound : exponent < 2047)
    (fraction_bound : fraction < 2 ^ 52) :
    ∃ word : Std.U64, FiniteWord word ∧ Word.exponent word = exponent ∧
      Word.fraction word = fraction := by
  let packed := exponent * 2 ^ 52 + fraction
  have packed_small : packed < 2047 * 2 ^ 52 := by
    calc
      packed < exponent * 2 ^ 52 + 2 ^ 52 := Nat.add_lt_add_left fraction_bound _
      _ = (exponent + 1) * 2 ^ 52 := by ring
      _ ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  have packed_bound : packed < 2 ^ 64 := packed_small.trans (by norm_num)
  let word := Std.U64.ofNatCore packed packed_bound
  have word_value : word.val = packed := Std.U64.ofNatCore_val_eq packed_bound
  refine ⟨word, ?_, ?_, ?_⟩
  · unfold FiniteWord
    rw [word_value]
    have limit : 2047 * 2 ^ 52 = 9218868437227405311 + 1 := by norm_num
    rw [limit] at packed_small
    exact Nat.le_of_lt_succ packed_small
  · unfold Word.exponent
    rw [word_value]
    dsimp only [packed]
    rw [Nat.mul_comm exponent, Nat.mul_add_div (Nat.two_pow_pos 52),
      Nat.div_eq_of_lt fraction_bound, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · unfold Word.fraction
    rw [word_value]
    dsimp only [packed]
    rw [Nat.mul_comm exponent, Nat.mul_add_mod, Nat.mod_eq_of_lt fraction_bound]

private theorem normalized_integer_word (number k : Nat) (k_bound : k < 10)
    (lower : 2 ^ k ≤ number) (upper : number < 2 ^ (k + 1)) :
    ∃ word : Std.U64, FiniteWord word ∧ Word.magnitude word = number * 2 ^ 1074 := by
    have k_le : k ≤ 52 := by omega
    let significand := number * 2 ^ (52 - k)
    have sig_lower : 2 ^ 52 ≤ significand := by
      calc
        2 ^ 52 = 2 ^ k * 2 ^ (52 - k) := by rw [← pow_add, Nat.add_sub_of_le k_le]
        _ ≤ significand := Nat.mul_le_mul_right _ lower
    have sig_upper : significand < 2 ^ 53 := by
      calc
        significand < 2 ^ (k + 1) * 2 ^ (52 - k) :=
          Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos _)
        _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
    have fraction_bound : significand - 2 ^ 52 < 2 ^ 52 := by
      have power : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by norm_num
      omega
    obtain ⟨word, finite, exponent, fraction⟩ :=
      packed_word (k + 1023) (significand - 2 ^ 52) (by omega) fraction_bound
    refine ⟨word, finite, ?_⟩
    rw [Word.magnitude, exponent, fraction, if_neg (by omega), Nat.add_sub_of_le sig_lower]
    dsimp only [significand]
    rw [mul_assoc, ← pow_add]
    have scale : 52 - k + (k + 1023 - 1) = 1074 := by omega
    rw [scale]

theorem small_integer_word (number : Nat) (small : number ≤ 512) :
    ∃ word : Std.U64, FiniteWord word ∧ Word.magnitude word = number * 2 ^ 1074 := by
  by_cases zero : number = 0
  · refine ⟨0#u64, by unfold FiniteWord; decide, ?_⟩
    norm_num [zero, Word.magnitude, Word.exponent, Word.fraction]
  · exact normalized_integer_word number (Nat.log 2 number)
      (Nat.log_lt_of_lt_pow zero (by norm_num; omega))
      (Nat.pow_log_le_self 2 zero) (Nat.lt_pow_succ_log_self (by decide) number)

theorem from_u64_exact (number : Std.U64) (small : number.val ≤ 512) :
    ∃ bound, reference.observation.upper.UpperBound.from_u64 number = ok (.Ok bound) ∧
      FiniteWord bound.bits ∧ Word.magnitude bound.bits = number.val * 2 ^ 1074 := by
  obtain ⟨word, finite, value⟩ := small_integer_word number.val small
  have units : productUnits word = number.val * 2 ^ 2148 := by
    unfold productUnits
    rw [value, mul_assoc, ← pow_add]
  have least : LeastUpper (number.val * 2 ^ 2148) word := by
    refine ⟨finite, Nat.le_of_eq units.symm, ?_⟩
    intro other other_finite before
    have strictly := Nat.mul_lt_mul_of_pos_right
      (magnitude_strict_mono other word other_finite finite before) (Nat.two_pow_pos 1074)
    change productUnits other < productUnits word at strictly
    rw [units] at strictly
    exact strictly
  exact ⟨⟨word⟩, from_u64_from_least number word least, finite, value⟩

end Navier.SourceProofs.Arithmetic.UpperBoundIntegers

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundIntegers.small_integer_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundIntegers.small_integer_word
/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundIntegers.from_u64_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundIntegers.from_u64_exact
