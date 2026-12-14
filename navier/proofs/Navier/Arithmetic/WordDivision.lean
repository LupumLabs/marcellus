import Navier.Arithmetic.Shift
import Navier.Arithmetic.Subtract

/-! Restoring division consumes one source word without truncating its remainder. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

theorem modular_reduction (before divisor shifted result capacity : Nat) (bit carry borrow : Bool)
    (reduced : before < divisor) (divisor_bound : divisor < capacity)
    (result_bound : result < capacity)
    (shifted_value : shifted + carry.toNat * capacity = 2 * before + bit.toNat)
    (subtracted : result + divisor = shifted + borrow.toNat * capacity)
    (taken : carry = true ∨ divisor ≤ shifted) :
    result + divisor = 2 * before + bit.toNat ∧ result < divisor := by
  have bit_bound : bit.toNat ≤ 1 := by cases bit <;> decide
  cases carry <;> cases borrow <;>
    simp only [Bool.toNat_true, Bool.toNat_false, zero_mul, one_mul, Nat.add_zero,
      Bool.false_eq_true, false_or, true_or] at shifted_value subtracted taken <;> omega

theorem divide_word_spec {N : Std.Usize} (initial : reference.Register N)
    (numerator : Std.U64) (divisor : reference.NonZeroRegister N)
    (reduced : denote initial < denote divisor) :
    reference.Register.divide_word initial numerator divisor ⦃ returned =>
      denote initial * radix + numerator.val =
        returned.1.val * denote divisor + denote returned.2 ∧
      denote returned.2 < denote divisor ⦄ := by
  unfold reference.Register.divide_word reference.Register.divide_word_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, bit) => bit.val)
    (inv := fun (current, current_divisor, quotient, bit) => bit.val ≤ 64 ∧
      current_divisor = divisor ∧ denote current < denote divisor ∧
      quotient.val % 2 ^ bit.val = 0 ∧
      denote initial * radix + numerator.val = quotient.val * denote divisor +
        denote current * 2 ^ bit.val + numerator.val % 2 ^ bit.val)
    (post := fun returned => denote initial * radix + numerator.val =
      returned.1.val * denote divisor + denote returned.2 ∧ denote returned.2 < denote divisor)
    (body := fun (current, current_divisor, quotient, bit) =>
      reference.Register.divide_word_loop.body numerator current current_divisor quotient bit)
    (x := (initial, divisor, 0#u64, 64#u32))
  · rintro ⟨current, current_divisor, quotient, bit⟩
      ⟨bound, same_divisor, remainder_bound, clear, arithmetic⟩
    dsimp only
    rw [same_divisor]
    by_cases empty : bit = 0#u32
    · subst bit
      unfold reference.Register.divide_word_loop.body
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · change denote initial * radix + numerator.val = quotient.val * denote divisor +
          denote current * 2 ^ 0 + numerator.val % 2 ^ 0 at arithmetic
        simpa only [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero] using arithmetic
      · exact remainder_bound
    · have positive : 0 < bit.val := by scalar_tac
      obtain ⟨previous, decremented, previous_value⟩ := spec_imp_exists
        (Std.U32.sub_spec (x := bit) (y := 1#u32) (by scalar_tac))
      have successor : bit.val = previous.val + 1 := by scalar_tac
      have previous_bound : previous.val < 64 := by omega
      obtain ⟨input, read_bit, input_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftRight_spec numerator previous previous_bound)
      let incoming := (input &&& 1#u64) != 0#u64
      have incoming_value : incoming.toNat = (numerator.val / 2 ^ previous.val) % 2 :=
        input_bit_value numerator input previous.val
          (by simpa [Nat.shiftRight_eq_div_pow] using input_value)
      obtain ⟨⟨carry, shifted⟩, shifted_call, shifted_value⟩ := spec_imp_exists (shift_spec current incoming)
      dsimp only at shifted_value
      obtain ⟨order, compared, order_spec⟩ := spec_imp_exists (compare_spec shifted divisor)
      obtain ⟨result, subtracted, borrow, result_value⟩ := spec_imp_exists (subtract_spec shifted divisor)
      obtain ⟨mask, mask_call, mask_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftLeft_spec 1#u64 previous previous_bound)
      have power_bound : 2 ^ previous.val < radix := Nat.pow_lt_pow_right (by decide) previous_bound
      have mask_nat : mask.val = 2 ^ previous.val := by
        have representation : mask.val = 2 ^ previous.val % radix := by
          simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using mask_value
        exact representation.trans (Nat.mod_eq_of_lt power_bound)
      have quotient_clear : quotient.val % 2 ^ (previous.val + 1) = 0 := by
        simpa only [successor] using clear
      obtain ⟨set_value, set_clear⟩ := set_bit_value quotient mask previous.val quotient_clear mask_nat
      have next_clear := lower_zero quotient.val previous.val quotient_clear
      have split := Nat.mod_pow_succ (x := numerator.val) (b := 2) (k := previous.val)
      rw [← incoming_value] at split
      have flag : (bit != 0#u32) = true := by simp [empty]
      have body : reference.Register.divide_word_loop.body numerator current divisor quotient bit =
          ok (.cont (if carry = true ∨ order ≠ .lt then
            (result, divisor, quotient ||| mask, previous)
          else (shifted, divisor, quotient, previous))) := by
        unfold reference.Register.divide_word_loop.body
        rw [flag, if_pos rfl, decremented, bind_tc_ok, read_bit, bind_tc_ok]
        simp! only [lift, bind_tc_ok]
        rw [shifted_call, bind_tc_ok]
        cases carry <;> cases order <;>
          simp [compared, subtracted, mask_call]
      rw [body]
      simp only [spec_ok]
      split_ifs with taken
      · dsimp only
        have reduction : carry = true ∨ denote divisor ≤ denote shifted := by
          rcases taken with high | ordered
          · exact Or.inl high
          · right
            cases order with
            | lt => exact False.elim (ordered rfl)
            | eq => exact (Eq.symm order_spec).le
            | gt => exact Nat.le_of_lt order_spec
        obtain ⟨result_equation, result_reduced⟩ := modular_reduction
          (denote current) (denote divisor) (denote shifted) (denote result) (radix ^ N.val)
          incoming carry borrow remainder_bound (denote_bound divisor) (denote_bound result)
          shifted_value result_value reduction
        refine ⟨⟨by omega, rfl, result_reduced, set_clear, ?_⟩, by omega⟩
        rw [successor, split, pow_succ] at arithmetic
        rw [set_value]
        have scaled := congrArg (fun n => n * 2 ^ previous.val) result_equation
        nlinarith only [arithmetic, scaled]
      · dsimp only
        have no_carry : carry = false := by
          cases carry
          · rfl
          · exact False.elim (taken (Or.inl rfl))
        have less : order = .lt := by tauto
        have shifted_reduced : denote shifted < denote divisor := by
          simpa [less, Ordered, denote] using order_spec
        refine ⟨⟨by omega, rfl, shifted_reduced, next_clear, ?_⟩, by omega⟩
        rw [no_carry] at shifted_value
        simp only [Bool.toNat_false, zero_mul, Nat.add_zero] at shifted_value
        rw [successor, split, pow_succ] at arithmetic
        have scaled := congrArg (fun n => n * 2 ^ previous.val) shifted_value
        nlinarith only [arithmetic, scaled]
  · simp [reduced, radix]

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.modular_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.modular_reduction

/-- info: 'Navier.SourceProofs.Arithmetic.divide_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.divide_word_spec
