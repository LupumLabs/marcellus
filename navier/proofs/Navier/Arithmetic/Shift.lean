import Navier.Arithmetic.Register
import Navier.Arithmetic.Bits

/-! Limb shifts account for the discarded high bit. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

theorem shift_digit (word carry low high : Std.U64)
    (small : carry.val ≤ 1)
    (shifted : low.val = (word.val * 2) % radix)
    (overflow : high.val = word.val / 2 ^ 63) :
    (low ||| carry).val + high.val * radix = 2 * word.val + carry.val ∧
      high.val ≤ 1 := by
  have even : low.val = 2 * (word.val % 2 ^ 63) := by
    rw [shifted]
    have equality := Nat.mul_mod_mul_left 2 word.val (2 ^ 63)
    norm_num [radix, Nat.mul_comm] at equality ⊢
    exact equality
  have joined : 2 * (word.val % 2 ^ 63) + carry.val =
      (2 * (word.val % 2 ^ 63)) ||| carry.val := by
    have equality := Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega : carry.val < 2 ^ 1)
      (word.val % 2 ^ 63)
    norm_num at equality ⊢
    exact equality
  have decomposition := Nat.mod_add_div word.val (2 ^ 63)
  have bounded : word.val < radix := word.bv.isLt
  constructor
  · rw [UScalar.val_or, even, ← joined, overflow]
    norm_num [radix] at decomposition ⊢
    omega
  · rw [overflow]
    norm_num [radix] at bounded ⊢
    omega

theorem shift_loop_spec {N : Std.Usize} (original : reference.Register N)
    (input : Std.U64) (small : input.val ≤ 1) :
    reference.Register.shift_in_loop original input 0#usize ⦃ returned =>
      denote returned.1 + returned.2.val * radix ^ N.val =
        2 * denote original + input.val ∧ returned.2.val ≤ 1 ⦄ := by
  unfold reference.Register.shift_in_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => N.val - index.val)
    (inv := fun (current, carry, index) => index.val ≤ N.val ∧ carry.val ≤ 1 ∧
      value current.limbs.val index.val + carry.val * radix ^ index.val =
        2 * value original.limbs.val index.val + input.val ∧
      ∀ j, index.val ≤ j → j < N.val → current.limbs.val[j]!.val = original.limbs.val[j]!.val)
    (post := fun returned => denote returned.1 + returned.2.val * radix ^ N.val =
      2 * denote original + input.val ∧ returned.2.val ≤ 1)
    (body := fun (current, carry, index) => reference.Register.shift_in_loop.body current carry index)
    (x := (original, input, 0#usize))
  · rintro ⟨current, carry, index⟩ ⟨bound, small_carry, arithmetic, untouched⟩
    dsimp only
    by_cases inside : index.val < N.val
    · have admitted : index < N := by simpa using inside
      obtain ⟨word, read, word_value⟩ := spec_imp_exists
        (Array.index_usize_spec current.limbs index (by simpa using inside))
      have digit : current.limbs.val[index.val]!.val = word.val := by
        have h : index.val < current.limbs.val.length := by simpa using inside
        simp only [getElem!_pos current.limbs.val index.val h, word_value]
      obtain ⟨low, left, low_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftLeft_IScalar_spec word 1#i32 (by decide) (by decide))
      obtain ⟨high, right, high_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
      have low_nat : low.val = (word.val * 2) % radix := by
        simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
      have high_nat : high.val = word.val / 2 ^ 63 := by
        simpa [Nat.shiftRight_eq_div_pow] using high_value
      obtain ⟨digit_equation, high_small⟩ := shift_digit word carry low high small_carry low_nat high_nat
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec current.limbs index (low ||| carry) (by simpa using inside))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have successor : next.val = index.val + 1 := by scalar_tac
      have body : reference.Register.shift_in_loop.body current carry index =
          ok (.cont (⟨current.limbs.set index (low ||| carry)⟩, high, next)) := by
        unfold reference.Register.shift_in_loop.body
        rw [if_pos admitted, read, bind_tc_ok, left, bind_tc_ok]
        simp! only [lift, bind_tc_ok]
        rw [update_eq, bind_tc_ok, right, bind_tc_ok, advanced, bind_tc_ok]
      rw [body]
      simp only [spec_ok]
      refine ⟨⟨by omega, high_small, ?_, ?_⟩, by omega⟩
      · rw [successor, value_set_next _ _ _ (by simpa using inside), value_succ, pow_succ]
        have preserved := untouched index.val (Nat.le_refl _) inside
        rw [← preserved, digit]
        have scaled := congrArg (fun n => n * radix ^ index.val) digit_equation
        nlinarith only [arithmetic, scaled]
      · intro j after within
        have same : (current.limbs.set index (low ||| carry)).val[j]! = current.limbs.val[j]! := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_ne current.limbs index j (low ||| carry) (by omega)
        rw [same]
        exact untouched j (by omega) within
    · have final_count : index.val = N.val := by omega
      have finished : ¬index < N := by simpa using inside
      unfold reference.Register.shift_in_loop.body
      rw [if_neg finished]
      simp only [spec_ok]
      rw [final_count] at arithmetic
      exact ⟨arithmetic, small_carry⟩
  · simp [value_zero, small]

theorem shift_spec {N : Std.Usize} (register : reference.Register N) (bit : Bool) :
    reference.Register.shift_in register bit ⦃ returned =>
      denote returned.2 + returned.1.toNat * radix ^ N.val =
        2 * denote register + bit.toNat ⦄ := by
  let input := core.convert.num.FromU64Bool.from bit
  have input_value : input.val = bit.toNat := by
    cases bit <;> simp [input, core.convert.num.FromU64Bool.from]
  obtain ⟨⟨result, carry⟩, called, arithmetic, small⟩ := spec_imp_exists
    (shift_loop_spec register input (by rw [input_value]; cases bit <;> decide))
  dsimp only at arithmetic small
  have carry_value := flag_value carry small
  unfold reference.Register.shift_in
  simp! only [lift, bind_tc_ok]
  rw [called, bind_tc_ok]
  simp! only [spec_ok, carry_value, ← input_value]
  exact arithmetic

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.shift_digit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.shift_digit

/-- info: 'Navier.SourceProofs.Arithmetic.shift_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.shift_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.shift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.shift_spec
