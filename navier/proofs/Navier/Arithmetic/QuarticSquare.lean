import Navier.Arithmetic.QuarticShared
import Navier.Arithmetic.Square

/-! Exactness of the freshly extracted concrete 132-to-264 schoolbook square.
The numerical row bound is not needed: this theorem covers every 132-limb input. -/

open Aeneas Aeneas.Std Result WP NavierQuarticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square

namespace Navier.SourceProofs.Arithmetic.QuarticSquare

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

theorem square_capacity (input : reference.Register 132#usize) :
    denote input * denote input < radix ^ 264 := by
  have bounded : denote input < radix ^ 132 := denote_bound input
  calc
    _ ≤ denote input * radix ^ 132 := Nat.mul_le_mul_left _ (Nat.le_of_lt bounded)
    _ < radix ^ 132 * radix ^ 132 := Nat.mul_lt_mul_of_pos_right bounded (Nat.pow_pos (by decide))
    _ = _ := by rw [← pow_add]

/-- The actual inner loop keeps the input, one widened row prefix and its carry.
Every untouched high word remains zero until the outer loop inserts that carry. -/
theorem inner_loop_spec (input : reference.Register 132#usize)
    (initial : Array Std.U64 264#usize) (first : Std.Usize) (first_bound : first.val < 132)
    (initial_zero : ZeroSuffix initial (first.val + 132)) :
    reference.quartic_square.square132_loop0_loop0 input initial first 0#u128 0#usize ⦃ returned =>
      returned.1 = input ∧
      value returned.2.1.val 264 + returned.2.2.val * radix ^ (first.val + 132) =
        value initial.val 264 +
          (arrayLimb input.limbs ⟨first.val, first_bound⟩).val * denote input * radix ^ first.val ∧
      returned.2.2.val < radix ∧ ZeroSuffix returned.2.1 (first.val + 132) ⦄ := by
  unfold reference.quartic_square.square132_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, _, second) => 132 - second.val)
    (inv := fun (words, carry, second) => second.val ≤ 132 ∧
      value words.val 264 + carry.val * radix ^ (first.val + second.val) =
        value initial.val 264 +
          (arrayLimb input.limbs ⟨first.val, first_bound⟩).val *
            value input.limbs.val second.val * radix ^ first.val ∧
      carry.val < radix ∧ ZeroSuffix words (first.val + 132))
    (post := fun returned => returned.1 = input ∧
      value returned.2.1.val 264 + returned.2.2.val * radix ^ (first.val + 132) =
        value initial.val 264 +
          (arrayLimb input.limbs ⟨first.val, first_bound⟩).val * denote input * radix ^ first.val ∧
      returned.2.2.val < radix ∧ ZeroSuffix returned.2.1 (first.val + 132))
    (body := fun (words, carry, second) =>
      reference.quartic_square.square132_loop0_loop0.body input first words carry second)
    (x := (initial, 0#u128, 0#usize))
  · rintro ⟨words, carry, second⟩ ⟨second_bound, arithmetic, small_carry, high_zero⟩
    dsimp only
    by_cases inside : second.val < 132
    · have admitted : second < 132#usize := by scalar_tac
      have first_read := array_limb_read input.limbs first first_bound
      have second_read := array_limb_read input.limbs second inside
      obtain ⟨position, position_eq, position_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := second) (by scalar_tac))
      have position_count : position.val = first.val + second.val := by scalar_tac
      have position_bound : position.val < 264 := by omega
      have stored_read := array_limb_read words position position_bound
      obtain ⟨wide, next_carry, wide_eq, carry_eq, exact_digit, next_small⟩ :=
        multiply_accumulate_digit
          (arrayLimb input.limbs ⟨first.val, first_bound⟩)
          (arrayLimb input.limbs ⟨second.val, inside⟩)
          (arrayLimb words ⟨position.val, position_bound⟩) carry small_carry
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words position (UScalar.cast .U64 wide) (by scalar_tac))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := second) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = second.val + 1 := by scalar_tac
      have body_eq : reference.quartic_square.square132_loop0_loop0.body input first words carry second =
          ok (.cont (words.set position (UScalar.cast .U64 wide), next_carry, next)) := by
        unfold reference.quartic_square.square132_loop0_loop0.body
        simp only [if_pos admitted, first_read, second_read, position_eq, stored_read,
          bind_tc_ok, lift]
        rw [← bind_assoc_eq] at wide_eq
        rw [← bind_assoc_eq, ← bind_assoc_eq, wide_eq, bind_tc_ok]
        simp only [update_eq, carry_eq, advance_eq, bind_tc_ok]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, next_small, ?_⟩, by omega⟩
      · have updated_value := array_set_value words position (UScalar.cast .U64 wide) position_bound
        simp only [show (264#usize : Std.Usize).val = 264 by scalar_tac] at updated_value
        have scaled := congrArg (fun number => number * radix ^ position.val) exact_digit
        have shifted_power : radix ^ position.val = radix ^ first.val * radix ^ second.val := by
          rw [position_count, pow_add]
        rw [shifted_power] at updated_value scaled
        rw [pow_add] at arithmetic
        rw [next_count, pow_add, pow_succ,
          array_value_succ input.limbs ⟨second.val, inside⟩]
        nlinarith only [updated_value, scaled, arithmetic]
      · exact zero_suffix_set_before words (first.val + 132) high_zero position
          (UScalar.cast .U64 wide) (by omega)
    · have finished : ¬second < 132#usize := by scalar_tac
      have final_count : second.val = 132 := by omega
      simp only [reference.quartic_square.square132_loop0_loop0.body, if_neg finished, spec_ok]
      exact ⟨True.intro, by simpa [final_count, denote] using arithmetic, small_carry, high_zero⟩
  · refine ⟨by scalar_tac, ?_, by simp [radix], initial_zero⟩
    simp [value_zero]

/-- One outer body call uses the exact input retained by the inner loop. -/
theorem outer_body_call (input : reference.Register 132#usize)
    (words digits : Array Std.U64 264#usize) (first position next : Std.Usize)
    (carry : Std.U128) (admitted : first < 132#usize)
    (inner_eq : reference.quartic_square.square132_loop0_loop0 input words first 0#u128 0#usize =
      ok (input, digits, carry))
    (position_eq : first + 132#usize = ok position)
    (update_eq : Array.update digits position (UScalar.cast .U64 carry) =
      ok (digits.set position (UScalar.cast .U64 carry)))
    (advance_eq : first + 1#usize = ok next) :
    reference.quartic_square.square132_loop0.body input words first =
      ok (.cont (input, digits.set position (UScalar.cast .U64 carry), next)) := by
  simp! only [reference.quartic_square.square132_loop0.body, if_pos admitted, inner_eq,
    position_eq, advance_eq, update_eq, bind_tc_ok, lift]

theorem schoolbook_step (number previous digit power : Nat) :
    number * previous + digit * number * power = number * (previous + digit * power) := by
  ring

/-- Keeping the width symbolic prevents expansion of the concrete 264-word
value while checking the bounded carry cast and zero-digit store. -/
theorem store_carry_value {N : Std.Usize} (digits : Array Std.U64 N) (carry : Std.U128)
    (position : Std.Usize) (position_bound : position.val < N.val)
    (fresh_digit : arrayLimb digits ⟨position.val, position_bound⟩ = 0#u64)
    (small_carry : carry.val < radix) :
    value (digits.set position (UScalar.cast .U64 carry)).val N.val =
      value digits.val N.val + carry.val * radix ^ position.val := by
  have cast_value : (UScalar.cast .U64 carry).val = carry.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact small_carry
  have updated_value := array_set_value digits position (UScalar.cast .U64 carry) position_bound
  rw [fresh_digit] at updated_value
  simpa only [show (0#u64 : Std.U64).val = 0 by rfl, Nat.zero_mul,
    Nat.add_zero, cast_value] using updated_value

/-- Storing the retained carry in the proved-zero next digit advances the
outer schoolbook prefix equation and its untouched high suffix. -/
theorem store_carry_spec (input : reference.Register 132#usize)
    (words digits : Array Std.U64 264#usize) (carry : Std.U128)
    (first position next : Std.Usize) (inside : first.val < 132)
    (position_bound : position.val < 264)
    (position_count : position.val = first.val + 132)
    (next_count : next.val = first.val + 1) (small_carry : carry.val < radix)
    (arithmetic : value words.val 264 = denote input * value input.limbs.val first.val)
    (inner_exact : value digits.val 264 + carry.val * radix ^ (first.val + 132) =
      value words.val 264 +
        (arrayLimb input.limbs ⟨first.val, inside⟩).val * denote input * radix ^ first.val)
    (inner_zero : ZeroSuffix digits (first.val + 132)) :
    value (digits.set position (UScalar.cast .U64 carry)).val 264 =
        denote input * value input.limbs.val next.val ∧
      ZeroSuffix (digits.set position (UScalar.cast .U64 carry)) (next.val + 132) := by
  constructor
  · have fresh_digit : arrayLimb digits ⟨position.val, position_bound⟩ = 0#u64 := by
      apply inner_zero ⟨position.val, position_bound⟩
      change first.val + 132 ≤ position.val
      omega
    have updated_value := store_carry_value digits carry position position_bound fresh_digit small_carry
    simp only [show (264#usize : Std.Usize).val = 264 by scalar_tac] at updated_value
    have shifted_power : radix ^ position.val = radix ^ (first.val + 132) := by rw [position_count]
    rw [shifted_power] at updated_value
    rw [next_count, array_value_succ input.limbs ⟨first.val, inside⟩]
    dsimp only
    calc
      _ = value digits.val 264 + carry.val * radix ^ (first.val + 132) := updated_value
      _ = value words.val 264 +
          (arrayLimb input.limbs ⟨first.val, inside⟩).val * denote input * radix ^ first.val := inner_exact
      _ = denote input * (value input.limbs.val first.val +
          (arrayLimb input.limbs ⟨first.val, inside⟩).val * radix ^ first.val) := by
            rw [arithmetic]
            exact schoolbook_step _ _ _ _
  · have zero_at : ZeroSuffix digits position.val := by
      simpa only [position_count] using inner_zero
    have preserved := zero_suffix_set_next digits position (UScalar.cast .U64 carry) zero_at
    simpa only [next_count, position_count, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using preserved

/-- The outer source state retains the borrowed input beside the output words. -/
abbrev OuterState := reference.Register 132#usize × Array Std.U64 264#usize × Std.Usize

def outerMeasure (state : OuterState) : Nat := 132 - state.2.2.val

def OuterInvariant (input : reference.Register 132#usize) (state : OuterState) : Prop :=
  state.1 = input ∧ state.2.2.val ≤ 132 ∧
    value state.2.1.val 264 = denote input * value input.limbs.val state.2.2.val ∧
    ZeroSuffix state.2.1 (state.2.2.val + 132)

/-- One source outer iteration preserves the prefix equation and decreases the
bounded cursor measure, or returns the completed full square. -/
theorem outer_step_spec (input : reference.Register 132#usize) (state : OuterState)
    (valid : OuterInvariant input state) :
    reference.quartic_square.square132_loop0.body state.1 state.2.1 state.2.2 ⦃ returned =>
      match returned with
      | .done words => value words.val 264 = denote input * denote input
      | .cont next => OuterInvariant input next ∧ outerMeasure next < outerMeasure state ⦄ := by
  rcases state with ⟨source, words, first⟩
  rcases valid with ⟨source_same, first_bound, arithmetic, high_zero⟩
  dsimp only at source_same first_bound arithmetic high_zero
  simp! only [outerMeasure, OuterInvariant, source_same]
  by_cases inside : first.val < 132
  · have admitted : first < 132#usize := by scalar_tac
    obtain ⟨⟨returned_input, digits, carry⟩, inner_eq, retained, inner_exact, small_carry, inner_zero⟩ :=
      spec_imp_exists (inner_loop_spec input words first inside high_zero)
    dsimp only at retained inner_exact small_carry inner_zero
    subst returned_input
    obtain ⟨position, position_eq, position_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := first) (y := 132#usize) (by scalar_tac))
    have position_count : position.val = first.val + 132 := by scalar_tac
    have position_bound : position.val < 264 := by omega
    obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
      (Array.update_spec digits position (UScalar.cast .U64 carry) (by scalar_tac))
    subst updated
    obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
    have next_count : next.val = first.val + 1 := by scalar_tac
    have body_eq : reference.quartic_square.square132_loop0.body input words first =
        ok (.cont (input, digits.set position (UScalar.cast .U64 carry), next)) := by
      exact outer_body_call input words digits first position next carry admitted
        inner_eq position_eq update_eq advance_eq
    rw [body_eq]
    simp only [spec_ok]
    refine ⟨⟨by trivial, by omega, ?_, ?_⟩, by omega⟩
    · exact (store_carry_spec input words digits carry first position next inside position_bound
        position_count next_count small_carry arithmetic inner_exact inner_zero).1
    · exact (store_carry_spec input words digits carry first position next inside position_bound
        position_count next_count small_carry arithmetic inner_exact inner_zero).2
  · have finished : ¬first < 132#usize := by scalar_tac
    have final_count : first.val = 132 := by omega
    simp only [reference.quartic_square.square132_loop0.body, if_neg finished, spec_ok]
    simpa [final_count, denote] using arithmetic

set_option backward.isDefEq.respectTransparency false in
/-- The actual outer loop threads the identical borrowed input and accumulates
its full schoolbook square from any state satisfying the prefix invariant. -/
theorem outer_loop_spec (input : reference.Register 132#usize)
    (initial : Array Std.U64 264#usize) (start : Std.Usize) (start_bound : start.val ≤ 132)
    (initial_exact : value initial.val 264 = denote input * value input.limbs.val start.val)
    (initial_zero : ZeroSuffix initial (start.val + 132)) :
    reference.quartic_square.square132_loop0 input initial start ⦃ returned =>
      value returned.val 264 = denote input * denote input ⦄ := by
  unfold reference.quartic_square.square132_loop0
  exact loop.spec_decr_nat outerMeasure (OuterInvariant input)
    (fun returned => value returned.val 264 = denote input * denote input)
    (fun (source, words, first) => reference.quartic_square.square132_loop0.body source words first)
    (input, initial, start) (by
      rintro ⟨source, words, first⟩ valid
      obtain ⟨flow, called, property⟩ := spec_imp_exists
        (outer_step_spec input (source, words, first) valid)
      simp! only [Prod.fst, Prod.snd, called, spec_ok]
      cases flow <;> exact property)
    ⟨rfl, start_bound, initial_exact, initial_zero⟩

/-- Totality and exactness of the actual public source call for every input. -/
theorem square132_spec (input : reference.Register 132#usize) :
    reference.quartic_square.square132 input ⦃ returned => denote returned = denote input * denote input ⦄ := by
  have empty : value (Array.repeat 264#usize 0#u64).val 264 = 0 :=
    Navier.SourceProofs.Tolerance.value_repeat_zero 264 (by decide)
  have initial_exact : value (Array.repeat 264#usize 0#u64).val 264 =
      denote input * value input.limbs.val (0#usize : Std.Usize).val := by
    simpa only [show (0#usize : Std.Usize).val = 0 by scalar_tac,
      value_zero, Nat.mul_zero] using empty
  have initial_zero : ZeroSuffix (Array.repeat 264#usize 0#u64) ((0#usize : Std.Usize).val + 132) := by
    intro position _
    exact zero_suffix_repeat position (by omega)
  obtain ⟨digits, called, arithmetic⟩ := spec_imp_exists
    (outer_loop_spec input (Array.repeat 264#usize 0#u64) 0#usize (by decide)
      initial_exact initial_zero)
  simp only [reference.quartic_square.square132, called, bind_tc_ok, spec_ok]
  simpa [denote] using arithmetic

theorem square132_total (input : reference.Register 132#usize) :
    ∃ returned, reference.quartic_square.square132 input = ok returned ∧
      denote returned = denote input * denote input ∧ denote returned < radix ^ 264 := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists (square132_spec input)
  refine ⟨returned, called, arithmetic, ?_⟩
  rw [arithmetic]
  exact square_capacity input

theorem square132_successful (input : reference.Register 132#usize)
    (returned : reference.Register 264#usize) (actual : reference.quartic_square.square132 input = ok returned) :
    denote returned = denote input * denote input := by
  have specification := square132_spec input
  simpa only [actual, spec_ok] using specification

end Navier.SourceProofs.Arithmetic.QuarticSquare
