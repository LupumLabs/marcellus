import Navier.Arithmetic.QuarticShared
import Navier.Arithmetic.QuarticCapacity
import Navier.Arithmetic.TripleProduct

/-! Actual source-call exactness for four finite magnitudes and an integer weight.
All small product carries are retained before the bounded output shift. -/

open Aeneas Aeneas.Std Result WP NavierQuarticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.QuarticCapacity

namespace Navier.SourceProofs.Arithmetic.QuarticProduct

set_option autoImplicit false
set_option warningAsError true
set_option exponentiation.threshold 20000
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The actual output loop writes every digit of the shifted three-limb input,
with an exact modulo interpretation even when the output width is insufficient. -/
theorem product_loop_spec (full : reference.Register 5#usize) (shift : Std.Usize)
    (initial : Array Std.U64 132#usize) :
    reference.quartic.product_loop full shift initial 0#usize ⦃ returned =>
      value returned.val 132 = denote full * 2 ^ shift.val % radix ^ 132 ⦄ := by
  unfold reference.quartic.product_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 132 - index.val)
    (inv := fun (words, index) => index.val ≤ 132 ∧
      value words.val index.val = denote full * 2 ^ shift.val % radix ^ index.val)
    (post := fun returned => value returned.val 132 = denote full * 2 ^ shift.val % radix ^ 132)
    (body := fun (words, index) => reference.quartic.product_loop.body full shift words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 132
    · have admitted : index < 132#usize := by scalar_tac
      obtain ⟨limb, read_eq, digit⟩ := spec_imp_exists (shifted_limb_spec full shift index)
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by scalar_tac))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : reference.quartic.product_loop.body full shift words index =
          ok (.cont (words.set index limb, next)) := by
        simp [reference.quartic.product_loop.body, admitted, QuarticShared.shifted_limb,
          read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ (by scalar_tac), arithmetic, digit, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ index.val) (b := radix)
          (x := denote full * 2 ^ shift.val)).symm
    · have finished : ¬index < 132#usize := by scalar_tac
      have final_count : index.val = 132 := by omega
      simp only [reference.quartic.product_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using arithmetic
  · simp [value_zero, Nat.mod_one]


theorem product_mod_spec (first second third fourth : binary64.Nonnegative) (coefficient : Std.U64)
    (first_shift : first.shift.val ≤ 2045) (second_shift : second.shift.val ≤ 2045)
    (third_shift : third.shift.val ≤ 2045) (fourth_shift : fourth.shift.val ≤ 2045) :
    reference.quartic.product first second third fourth coefficient ⦃ returned =>
      denote returned = coefficient.val * quarticMagnitude first second third fourth % radix ^ 132 ⦄ := by
  let initial : reference.Register 1#usize := ⟨Array.make 1#usize [first.significand]⟩
  have initial_value : denote initial = first.significand.val := by
    simp [initial, denote, value_succ, value_zero]
    rfl
  obtain ⟨⟨low1, carry1⟩, multiply1, exact1⟩ := spec_imp_exists
    (mul_word_spec initial second.significand)
  obtain ⟨digit1_0, read1_0, value1_0⟩ := spec_imp_exists
    (Array.index_usize_spec low1.limbs 0#usize (by scalar_tac))
  have low1_value : denote low1 = digit1_0.val := by
    change value low1.limbs.val 1 = _
    simp only [value_succ, value_zero, pow_zero, Nat.mul_one, Nat.zero_add]
    have at0 : low1.limbs.val[0]!.val = digit1_0.val := by
      have inside : 0 < low1.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low1.limbs.val 0 inside]
      exact congrArg UScalar.val value1_0.symm
    simp only [at0]
  let full1 : reference.Register 2#usize :=
    ⟨Array.make 2#usize [digit1_0, carry1]⟩
  have full1_value : denote full1 = first.significand.val * second.significand.val := by
    change denote low1 + carry1.val * radix ^ 1 = denote initial * second.significand.val at exact1
    rw [low1_value, initial_value] at exact1
    have assembled : denote full1 = (digit1_0.val) + carry1.val * radix ^ 1 := by
      simp [full1, denote, value_succ, value_zero]
      rfl
    exact assembled.trans (by simpa only [pow_one] using exact1)
  obtain ⟨⟨low2, carry2⟩, multiply2, exact2⟩ := spec_imp_exists
    (mul_word_spec full1 third.significand)
  obtain ⟨digit2_0, read2_0, value2_0⟩ := spec_imp_exists
    (Array.index_usize_spec low2.limbs 0#usize (by scalar_tac))
  obtain ⟨digit2_1, read2_1, value2_1⟩ := spec_imp_exists
    (Array.index_usize_spec low2.limbs 1#usize (by scalar_tac))
  have low2_value : denote low2 = digit2_0.val + digit2_1.val * radix := by
    change value low2.limbs.val 2 = _
    simp only [value_succ, value_zero, pow_zero, pow_one, Nat.mul_one, Nat.zero_add]
    have at0 : low2.limbs.val[0]!.val = digit2_0.val := by
      have inside : 0 < low2.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low2.limbs.val 0 inside]
      exact congrArg UScalar.val value2_0.symm
    have at1 : low2.limbs.val[1]!.val = digit2_1.val := by
      have inside : 1 < low2.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low2.limbs.val 1 inside]
      exact congrArg UScalar.val value2_1.symm
    simp only [at0, at1]
  let full2 : reference.Register 3#usize :=
    ⟨Array.make 3#usize [digit2_0, digit2_1, carry2]⟩
  have full2_value : denote full2 = first.significand.val * second.significand.val * third.significand.val := by
    change denote low2 + carry2.val * radix ^ 2 = denote full1 * third.significand.val at exact2
    rw [low2_value, full1_value] at exact2
    have assembled : denote full2 = (digit2_0.val + digit2_1.val * radix) + carry2.val * radix ^ 2 := by
      simp [full2, denote, value_succ, value_zero]
      rfl
    exact assembled.trans (by simpa only [pow_one] using exact2)
  obtain ⟨⟨low3, carry3⟩, multiply3, exact3⟩ := spec_imp_exists
    (mul_word_spec full2 fourth.significand)
  obtain ⟨digit3_0, read3_0, value3_0⟩ := spec_imp_exists
    (Array.index_usize_spec low3.limbs 0#usize (by scalar_tac))
  obtain ⟨digit3_1, read3_1, value3_1⟩ := spec_imp_exists
    (Array.index_usize_spec low3.limbs 1#usize (by scalar_tac))
  obtain ⟨digit3_2, read3_2, value3_2⟩ := spec_imp_exists
    (Array.index_usize_spec low3.limbs 2#usize (by scalar_tac))
  have low3_value : denote low3 = digit3_0.val + digit3_1.val * radix + digit3_2.val * radix ^ 2 := by
    change value low3.limbs.val 3 = _
    simp only [value_succ, value_zero, pow_zero, pow_one, Nat.mul_one, Nat.zero_add]
    have at0 : low3.limbs.val[0]!.val = digit3_0.val := by
      have inside : 0 < low3.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low3.limbs.val 0 inside]
      exact congrArg UScalar.val value3_0.symm
    have at1 : low3.limbs.val[1]!.val = digit3_1.val := by
      have inside : 1 < low3.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low3.limbs.val 1 inside]
      exact congrArg UScalar.val value3_1.symm
    have at2 : low3.limbs.val[2]!.val = digit3_2.val := by
      have inside : 2 < low3.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low3.limbs.val 2 inside]
      exact congrArg UScalar.val value3_2.symm
    simp only [at0, at1, at2]
  let full3 : reference.Register 4#usize :=
    ⟨Array.make 4#usize [digit3_0, digit3_1, digit3_2, carry3]⟩
  have full3_value : denote full3 = first.significand.val * second.significand.val * third.significand.val * fourth.significand.val := by
    change denote low3 + carry3.val * radix ^ 3 = denote full2 * fourth.significand.val at exact3
    rw [low3_value, full2_value] at exact3
    have assembled : denote full3 = (digit3_0.val + digit3_1.val * radix + digit3_2.val * radix ^ 2) + carry3.val * radix ^ 3 := by
      simp [full3, denote, value_succ, value_zero]
      rfl
    exact assembled.trans (by simpa only [pow_one] using exact3)
  obtain ⟨⟨low4, carry4⟩, multiply4, exact4⟩ := spec_imp_exists
    (mul_word_spec full3 coefficient)
  obtain ⟨digit4_0, read4_0, value4_0⟩ := spec_imp_exists
    (Array.index_usize_spec low4.limbs 0#usize (by scalar_tac))
  obtain ⟨digit4_1, read4_1, value4_1⟩ := spec_imp_exists
    (Array.index_usize_spec low4.limbs 1#usize (by scalar_tac))
  obtain ⟨digit4_2, read4_2, value4_2⟩ := spec_imp_exists
    (Array.index_usize_spec low4.limbs 2#usize (by scalar_tac))
  obtain ⟨digit4_3, read4_3, value4_3⟩ := spec_imp_exists
    (Array.index_usize_spec low4.limbs 3#usize (by scalar_tac))
  have low4_value : denote low4 = digit4_0.val + digit4_1.val * radix + digit4_2.val * radix ^ 2 + digit4_3.val * radix ^ 3 := by
    change value low4.limbs.val 4 = _
    simp only [value_succ, value_zero, pow_zero, pow_one, Nat.mul_one, Nat.zero_add]
    have at0 : low4.limbs.val[0]!.val = digit4_0.val := by
      have inside : 0 < low4.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low4.limbs.val 0 inside]
      exact congrArg UScalar.val value4_0.symm
    have at1 : low4.limbs.val[1]!.val = digit4_1.val := by
      have inside : 1 < low4.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low4.limbs.val 1 inside]
      exact congrArg UScalar.val value4_1.symm
    have at2 : low4.limbs.val[2]!.val = digit4_2.val := by
      have inside : 2 < low4.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low4.limbs.val 2 inside]
      exact congrArg UScalar.val value4_2.symm
    have at3 : low4.limbs.val[3]!.val = digit4_3.val := by
      have inside : 3 < low4.limbs.val.length := by scalar_tac
      simp only [getElem!_pos low4.limbs.val 3 inside]
      exact congrArg UScalar.val value4_3.symm
    simp only [at0, at1, at2, at3]
  let full4 : reference.Register 5#usize :=
    ⟨Array.make 5#usize [digit4_0, digit4_1, digit4_2, digit4_3, carry4]⟩
  have full4_value : denote full4 = first.significand.val * second.significand.val * third.significand.val * fourth.significand.val * coefficient.val := by
    change denote low4 + carry4.val * radix ^ 4 = denote full3 * coefficient.val at exact4
    rw [low4_value, full3_value] at exact4
    have assembled : denote full4 = (digit4_0.val + digit4_1.val * radix + digit4_2.val * radix ^ 2 + digit4_3.val * radix ^ 3) + carry4.val * radix ^ 4 := by
      simp [full4, denote, value_succ, value_zero]
      rfl
    exact assembled.trans (by simpa only [pow_one] using exact4)
  obtain ⟨shift2, added2, value2⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := first.shift) (y := second.shift) (by scalar_tac))
  obtain ⟨shift3, added3, value3⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := shift2) (y := third.shift) (by scalar_tac))
  obtain ⟨shift4, added4, value4⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := shift3) (y := fourth.shift) (by scalar_tac))
  have shift_count : shift4.val = first.shift.val + second.shift.val + third.shift.val + fourth.shift.val := by
    scalar_tac
  obtain ⟨words, filled, arithmetic⟩ := spec_imp_exists
    (product_loop_spec full4 shift4 (Array.repeat 132#usize 0#u64))
  rw [full4_value, shift_count] at arithmetic
  have factorization :
      first.significand.val * second.significand.val * third.significand.val * fourth.significand.val *
        coefficient.val * 2 ^ (first.shift.val + second.shift.val + third.shift.val + fourth.shift.val) =
      coefficient.val * quarticMagnitude first second third fourth := by
    rw [quartic_factorization]
    ring
  rw [factorization] at arithmetic
  dsimp only [initial, full1, full2, full3, full4] at multiply1 multiply2 multiply3 multiply4 filled
  simp! only [reference.quartic.product, QuarticShared.parts,
    NavierArithmeticSource.binary64.Nonnegative.parts, QuarticShared.from_limbs,
    QuarticShared.multiplication, bind_tc_ok, from_limbs_spec,
    multiply1, read1_0, multiply2, read2_0, read2_1,
    multiply3, read3_0, read3_1, read3_2,
    multiply4, read4_0, read4_1, read4_2, read4_3,
    added2, added3, added4, filled, spec_ok, denote]
  exact arithmetic

theorem product_spec (first second third fourth : binary64.Nonnegative) (coefficient : Std.U64)
    (first_valid : MagnitudeValid first) (second_valid : MagnitudeValid second)
    (third_valid : MagnitudeValid third) (fourth_valid : MagnitudeValid fourth)
    (coefficient_bound : coefficient.val ≤ 2 ^ 15) :
    reference.quartic.product first second third fourth coefficient ⦃ returned =>
      denote returned = coefficient.val * quarticMagnitude first second third fourth ⦄ := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists
    (product_mod_spec first second third fourth coefficient first_valid.2 second_valid.2 third_valid.2 fourth_valid.2)
  have fits : coefficient.val * quarticMagnitude first second third fourth < radix ^ 132 :=
    (weighted_bound first second third fourth first_valid second_valid third_valid fourth_valid
      coefficient.val coefficient_bound).trans (lt_trans (Nat.pow_lt_pow_right (by decide) (by decide) : (2 ^ 8407 : Nat) < 2 ^ 8413) row_limit_lt_register132)
  rw [Nat.mod_eq_of_lt fits] at arithmetic
  simpa only [called, spec_ok] using arithmetic

end Navier.SourceProofs.Arithmetic.QuarticProduct
