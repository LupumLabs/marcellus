import Aeneas

/-! Bit extraction and insertion for the restoring quotient. -/

open Aeneas Aeneas.Std

namespace Navier.SourceProofs.Arithmetic

theorem flag_value (word : Std.U64) (small : word.val ≤ 1) :
    (word != 0#u64).toNat = word.val := by
  by_cases zero : word = 0#u64
  · simp [zero]
  · have flag : (word != 0#u64) = true := by simp [zero]
    rw [flag]
    have nonzero : word.val ≠ 0 := by scalar_tac
    simp only [Bool.toNat_true]
    omega

theorem input_bit_value (numerator shifted : Std.U64) (bit : Nat)
    (shifted_value : shifted.val = numerator.val / 2 ^ bit) :
    ((shifted &&& 1#u64) != 0#u64).toNat = (numerator.val / 2 ^ bit) % 2 := by
  have mask : (shifted &&& 1#u64).val = shifted.val % 2 := by
    rw [UScalar.val_and]
    change shifted.val &&& (2 ^ 1 - 1) = shifted.val % 2 ^ 1
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  rw [flag_value _ (by rw [mask]; omega), mask, shifted_value]

theorem lower_zero (number bit : Nat) (clear : number % 2 ^ (bit + 1) = 0) :
    number % 2 ^ bit = 0 := by
  have equality := Nat.mod_mul_right_mod number (2 ^ bit) 2
  rw [← pow_succ, clear, Nat.zero_mod] at equality
  exact equality.symm

theorem set_bit_value (quotient mask : Std.U64) (bit : Nat)
    (clear : quotient.val % 2 ^ (bit + 1) = 0)
    (mask_value : mask.val = 2 ^ bit) :
    (quotient ||| mask).val = quotient.val + 2 ^ bit ∧
      (quotient ||| mask).val % 2 ^ bit = 0 := by
  have multiple : 2 ^ (bit + 1) * (quotient.val / 2 ^ (bit + 1)) = quotient.val := by
    have split := Nat.mod_add_div quotient.val (2 ^ (bit + 1))
    omega
  have smaller : 2 ^ bit < 2 ^ (bit + 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have joined := Nat.two_pow_add_eq_or_of_lt smaller (quotient.val / 2 ^ (bit + 1))
  rw [multiple] at joined
  have exact_value : (quotient ||| mask).val = quotient.val + 2 ^ bit := by
    rw [UScalar.val_or, mask_value, ← joined]
  refine ⟨exact_value, ?_⟩
  rw [exact_value, Nat.add_mod, lower_zero _ _ clear]
  simp

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.flag_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.flag_value

/-- info: 'Navier.SourceProofs.Arithmetic.input_bit_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.input_bit_value

/-- info: 'Navier.SourceProofs.Arithmetic.lower_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.lower_zero

/-- info: 'Navier.SourceProofs.Arithmetic.set_bit_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.set_bit_value
