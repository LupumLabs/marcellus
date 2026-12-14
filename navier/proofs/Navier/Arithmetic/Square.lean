import Navier.Arithmetic.Product
import Navier.Arithmetic.Addition
import Navier.Arithmetic.Limbs

/-!
The actual fixed-width source kernel squares every unsigned 99-limb register.
The proof retains the inner carry, the zero high suffix and the borrowed input;
it does not use the narrower bound for successfully evaluated triple rows.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Accumulation

namespace Navier.SourceProofs.Arithmetic.Square

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-- A digit with its source array bound present in the type. -/
abbrev arrayLimb {N : Std.Usize} (words : Array Std.U64 N) (index : Fin N.val) : Std.U64 :=
  Limbs.arrayLimb words index

/-- The words beyond this threshold are still the initial zero words. -/
def ZeroSuffix {N : Std.Usize} (words : Array Std.U64 N) (start : Nat) : Prop :=
  ∀ index : Fin N.val, start ≤ index.val → arrayLimb words index = 0#u64

theorem array_limb_read {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (inside : index.val < N.val) :
    Array.index_usize words index = ok (arrayLimb words ⟨index.val, inside⟩) :=
  Limbs.array_limb_read words index inside

theorem array_limb_set_ne {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (replacement : Std.U64) (position : Fin N.val) (distinct : index.val ≠ position.val) :
    arrayLimb (words.set index replacement) position = arrayLimb words position := by
  have before : position.val < words.val.length := by rw [words.property]; exact position.isLt
  have after : position.val < (words.set index replacement).val.length := by
    rw [(words.set index replacement).property]
    exact position.isLt
  have same := Array.getElem!_Nat_set_ne words index position.val replacement distinct
  simpa only [Array.getElem!_Nat_eq, getElem!_pos words.val position.val before,
    getElem!_pos (words.set index replacement).val position.val after, Limbs.arrayLimb] using same

theorem array_set_value {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (replacement : Std.U64) (inside : index.val < N.val) :
    value (words.set index replacement).val N.val +
      (arrayLimb words ⟨index.val, inside⟩).val * radix ^ index.val =
    value words.val N.val + replacement.val * radix ^ index.val := by
  have within : index.val < words.val.length := by rw [words.property]; exact inside
  simpa only [getElem!_pos words.val index.val within, Limbs.arrayLimb] using
    (value_set_weight words index replacement N.val inside (Nat.le_refl _))

theorem array_value_succ {N : Std.Usize} (words : Array Std.U64 N) (index : Fin N.val) :
    value words.val (index.val + 1) = value words.val index.val +
      (arrayLimb words index).val * radix ^ index.val :=
  Limbs.array_value_succ words index

theorem zero_suffix_set_before {N : Std.Usize} (words : Array Std.U64 N) (start : Nat)
    (zero : ZeroSuffix words start) (index : Std.Usize) (replacement : Std.U64)
    (before : index.val < start) : ZeroSuffix (words.set index replacement) start := by
  intro position after
  rw [array_limb_set_ne words index replacement position (by omega)]
  exact zero position after

theorem zero_suffix_set_next {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (replacement : Std.U64) (zero : ZeroSuffix words index.val) :
    ZeroSuffix (words.set index replacement) (index.val + 1) := by
  intro position after
  rw [array_limb_set_ne words index replacement position (by omega)]
  exact zero position (by omega)

theorem zero_suffix_repeat {N : Std.Usize} : ZeroSuffix (Array.repeat N 0#u64) 0 := by
  intro position _
  simp [Limbs.arrayLimb, Array.repeat]

theorem multiply_accumulate_bound (a b stored carry : Nat)
    (a_bound : a < radix) (b_bound : b < radix)
    (stored_bound : stored < radix) (carry_bound : carry < radix) :
    a * b + stored + carry < radix * radix := by
  have product_bound := Nat.mul_le_mul (show a ≤ radix - 1 by omega)
    (show b ≤ radix - 1 by omega)
  have stored_upper : stored ≤ radix - 1 := by omega
  have carry_upper : carry ≤ radix - 1 := by omega
  have predecessor : radix - 1 + 1 = radix := by decide
  nlinarith

/-- The actual three-addend u128 expression and its source shift keep one exact
base-2^64 digit and a carry which again fits one limb. -/
theorem multiply_accumulate_digit (first second stored : Std.U64) (carry : Std.U128)
    (small_carry : carry.val < radix) :
    ∃ wide next,
      (do
        let product ← core.convert.num.FromU128U64.from first *
          core.convert.num.FromU128U64.from second
        let subtotal ← product + core.convert.num.FromU128U64.from stored
        subtotal + carry) = ok wide ∧
      wide >>> 64#i32 = ok next ∧
      (UScalar.cast .U64 wide).val + next.val * radix =
        first.val * second.val + stored.val + carry.val ∧
      next.val < radix := by
  have bounded := multiply_accumulate_bound first.val second.val stored.val carry.val
    first.bv.isLt second.bv.isLt stored.bv.isLt small_carry
  have wide_bound : first.val * second.val + stored.val + carry.val < 2 ^ 128 := by
    simpa only [radix, ← pow_add] using bounded
  obtain ⟨product, product_eq, product_value⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := core.convert.num.FromU128U64.from first)
      (y := core.convert.num.FromU128U64.from second) (by
        simp only [core.convert.num.FromU128U64.from_val_eq]
        scalar_tac))
  have product_nat : product.val = first.val * second.val := by
    simpa only [core.convert.num.FromU128U64.from_val_eq] using product_value
  obtain ⟨subtotal, subtotal_eq, subtotal_value⟩ := spec_imp_exists
    (Std.U128.add_spec (x := product) (y := core.convert.num.FromU128U64.from stored)
      (by simp only [core.convert.num.FromU128U64.from_val_eq]; scalar_tac))
  have subtotal_nat : subtotal.val = first.val * second.val + stored.val := by
    simpa only [core.convert.num.FromU128U64.from_val_eq, product_nat] using subtotal_value
  obtain ⟨wide, wide_eq, wide_value⟩ := spec_imp_exists
    (Std.U128.add_spec (x := subtotal) (y := carry) (by scalar_tac))
  obtain ⟨next, next_eq, next_value, _⟩ := spec_imp_exists
    (Std.U128.ShiftRight_IScalar_spec wide 64#i32 (by decide) (by decide))
  have next_nat : next.val = wide.val / radix := by
    simpa [Nat.shiftRight_eq_div_pow, radix] using next_value
  have low_nat : (UScalar.cast .U64 wide).val = wide.val % radix := by
    simp [UScalar.cast_val_eq, radix]
  refine ⟨wide, next, ?_, next_eq, ?_, ?_⟩
  · simp only [product_eq, bind_tc_ok, subtotal_eq, wide_eq]
  · rw [low_nat, next_nat, Nat.mul_comm (wide.val / radix), Nat.mod_add_div,
      wide_value, subtotal_nat]
  · rw [next_nat]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
    simpa only [wide_value, subtotal_nat] using bounded

theorem square_capacity (input : reference.Register 99#usize) :
    denote input * denote input < radix ^ 198 := by
  have bounded : denote input < radix ^ 99 := denote_bound input
  calc
    _ ≤ denote input * radix ^ 99 := Nat.mul_le_mul_left _ (Nat.le_of_lt bounded)
    _ < radix ^ 99 * radix ^ 99 := Nat.mul_lt_mul_of_pos_right bounded (Nat.pow_pos (by decide))
    _ = _ := by rw [← pow_add]

/-- The actual inner loop keeps the input, one widened row prefix and its carry.
Every untouched high word remains zero until the outer loop inserts that carry. -/
theorem inner_loop_spec (input : reference.Register 99#usize)
    (initial : Array Std.U64 198#usize) (first : Std.Usize) (first_bound : first.val < 99)
    (initial_zero : ZeroSuffix initial (first.val + 99)) :
    reference.square.square99_loop0_loop0 input initial first 0#u128 0#usize ⦃ returned =>
      returned.1 = input ∧
      value returned.2.1.val 198 + returned.2.2.val * radix ^ (first.val + 99) =
        value initial.val 198 +
          (arrayLimb input.limbs ⟨first.val, first_bound⟩).val * denote input * radix ^ first.val ∧
      returned.2.2.val < radix ∧ ZeroSuffix returned.2.1 (first.val + 99) ⦄ := by
  unfold reference.square.square99_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, _, second) => 99 - second.val)
    (inv := fun (words, carry, second) => second.val ≤ 99 ∧
      value words.val 198 + carry.val * radix ^ (first.val + second.val) =
        value initial.val 198 +
          (arrayLimb input.limbs ⟨first.val, first_bound⟩).val *
            value input.limbs.val second.val * radix ^ first.val ∧
      carry.val < radix ∧ ZeroSuffix words (first.val + 99))
    (post := fun returned => returned.1 = input ∧
      value returned.2.1.val 198 + returned.2.2.val * radix ^ (first.val + 99) =
        value initial.val 198 +
          (arrayLimb input.limbs ⟨first.val, first_bound⟩).val * denote input * radix ^ first.val ∧
      returned.2.2.val < radix ∧ ZeroSuffix returned.2.1 (first.val + 99))
    (body := fun (words, carry, second) =>
      reference.square.square99_loop0_loop0.body input first words carry second)
    (x := (initial, 0#u128, 0#usize))
  · rintro ⟨words, carry, second⟩ ⟨second_bound, arithmetic, small_carry, high_zero⟩
    dsimp only
    by_cases inside : second.val < 99
    · have admitted : second < 99#usize := by scalar_tac
      have first_read := array_limb_read input.limbs first first_bound
      have second_read := array_limb_read input.limbs second inside
      obtain ⟨position, position_eq, position_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := second) (by scalar_tac))
      have position_count : position.val = first.val + second.val := by scalar_tac
      have position_bound : position.val < 198 := by omega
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
      have body_eq : reference.square.square99_loop0_loop0.body input first words carry second =
          ok (.cont (words.set position (UScalar.cast .U64 wide), next_carry, next)) := by
        unfold reference.square.square99_loop0_loop0.body
        simp only [if_pos admitted, first_read, second_read, position_eq, stored_read,
          bind_tc_ok, lift]
        rw [← bind_assoc_eq] at wide_eq
        rw [← bind_assoc_eq, ← bind_assoc_eq, wide_eq, bind_tc_ok]
        simp only [update_eq, carry_eq, advance_eq, bind_tc_ok]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, next_small, ?_⟩, by omega⟩
      · have updated_value := array_set_value words position (UScalar.cast .U64 wide) position_bound
        simp only [show (198#usize : Std.Usize).val = 198 by scalar_tac] at updated_value
        have scaled := congrArg (fun number => number * radix ^ position.val) exact_digit
        have shifted_power : radix ^ position.val = radix ^ first.val * radix ^ second.val := by
          rw [position_count, pow_add]
        rw [shifted_power] at updated_value scaled
        rw [pow_add] at arithmetic
        rw [next_count, pow_add, pow_succ,
          array_value_succ input.limbs ⟨second.val, inside⟩]
        nlinarith only [updated_value, scaled, arithmetic]
      · exact zero_suffix_set_before words (first.val + 99) high_zero position
          (UScalar.cast .U64 wide) (by omega)
    · have finished : ¬second < 99#usize := by scalar_tac
      have final_count : second.val = 99 := by omega
      simp only [reference.square.square99_loop0_loop0.body, if_neg finished, spec_ok]
      exact ⟨True.intro, by simpa [final_count, denote] using arithmetic, small_carry, high_zero⟩
  · refine ⟨by scalar_tac, ?_, by simp [radix], initial_zero⟩
    simp [value_zero]

/-- One outer body call uses the exact input retained by the inner loop. -/
theorem outer_body_call (input : reference.Register 99#usize)
    (words digits : Array Std.U64 198#usize) (first position next : Std.Usize)
    (carry : Std.U128) (admitted : first < 99#usize)
    (inner_eq : reference.square.square99_loop0_loop0 input words first 0#u128 0#usize =
      ok (input, digits, carry))
    (position_eq : first + 99#usize = ok position)
    (update_eq : Array.update digits position (UScalar.cast .U64 carry) =
      ok (digits.set position (UScalar.cast .U64 carry)))
    (advance_eq : first + 1#usize = ok next) :
    reference.square.square99_loop0.body input words first =
      ok (.cont (input, digits.set position (UScalar.cast .U64 carry), next)) := by
  simp! only [reference.square.square99_loop0.body, if_pos admitted, inner_eq,
    position_eq, advance_eq, update_eq, bind_tc_ok, lift]

theorem schoolbook_step (number previous digit power : Nat) :
    number * previous + digit * number * power = number * (previous + digit * power) := by
  ring

/-- Keeping the width symbolic prevents expansion of the concrete 198-word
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
theorem store_carry_spec (input : reference.Register 99#usize)
    (words digits : Array Std.U64 198#usize) (carry : Std.U128)
    (first position next : Std.Usize) (inside : first.val < 99)
    (position_bound : position.val < 198)
    (position_count : position.val = first.val + 99)
    (next_count : next.val = first.val + 1) (small_carry : carry.val < radix)
    (arithmetic : value words.val 198 = denote input * value input.limbs.val first.val)
    (inner_exact : value digits.val 198 + carry.val * radix ^ (first.val + 99) =
      value words.val 198 +
        (arrayLimb input.limbs ⟨first.val, inside⟩).val * denote input * radix ^ first.val)
    (inner_zero : ZeroSuffix digits (first.val + 99)) :
    value (digits.set position (UScalar.cast .U64 carry)).val 198 =
        denote input * value input.limbs.val next.val ∧
      ZeroSuffix (digits.set position (UScalar.cast .U64 carry)) (next.val + 99) := by
  constructor
  · have fresh_digit : arrayLimb digits ⟨position.val, position_bound⟩ = 0#u64 := by
      apply inner_zero ⟨position.val, position_bound⟩
      change first.val + 99 ≤ position.val
      omega
    have updated_value := store_carry_value digits carry position position_bound fresh_digit small_carry
    simp only [show (198#usize : Std.Usize).val = 198 by scalar_tac] at updated_value
    have shifted_power : radix ^ position.val = radix ^ (first.val + 99) := by rw [position_count]
    rw [shifted_power] at updated_value
    rw [next_count, array_value_succ input.limbs ⟨first.val, inside⟩]
    dsimp only
    calc
      _ = value digits.val 198 + carry.val * radix ^ (first.val + 99) := updated_value
      _ = value words.val 198 +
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
abbrev OuterState := reference.Register 99#usize × Array Std.U64 198#usize × Std.Usize

def outerMeasure (state : OuterState) : Nat := 99 - state.2.2.val

def OuterInvariant (input : reference.Register 99#usize) (state : OuterState) : Prop :=
  state.1 = input ∧ state.2.2.val ≤ 99 ∧
    value state.2.1.val 198 = denote input * value input.limbs.val state.2.2.val ∧
    ZeroSuffix state.2.1 (state.2.2.val + 99)

/-- One source outer iteration preserves the prefix equation and decreases the
bounded cursor measure, or returns the completed full square. -/
theorem outer_step_spec (input : reference.Register 99#usize) (state : OuterState)
    (valid : OuterInvariant input state) :
    reference.square.square99_loop0.body state.1 state.2.1 state.2.2 ⦃ returned =>
      match returned with
      | .done words => value words.val 198 = denote input * denote input
      | .cont next => OuterInvariant input next ∧ outerMeasure next < outerMeasure state ⦄ := by
  rcases state with ⟨source, words, first⟩
  rcases valid with ⟨source_same, first_bound, arithmetic, high_zero⟩
  dsimp only at source_same first_bound arithmetic high_zero
  simp! only [outerMeasure, OuterInvariant, source_same]
  by_cases inside : first.val < 99
  · have admitted : first < 99#usize := by scalar_tac
    obtain ⟨⟨returned_input, digits, carry⟩, inner_eq, retained, inner_exact, small_carry, inner_zero⟩ :=
      spec_imp_exists (inner_loop_spec input words first inside high_zero)
    dsimp only at retained inner_exact small_carry inner_zero
    subst returned_input
    obtain ⟨position, position_eq, position_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := first) (y := 99#usize) (by scalar_tac))
    have position_count : position.val = first.val + 99 := by scalar_tac
    have position_bound : position.val < 198 := by omega
    obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
      (Array.update_spec digits position (UScalar.cast .U64 carry) (by scalar_tac))
    subst updated
    obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
    have next_count : next.val = first.val + 1 := by scalar_tac
    have body_eq : reference.square.square99_loop0.body input words first =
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
  · have finished : ¬first < 99#usize := by scalar_tac
    have final_count : first.val = 99 := by omega
    simp only [reference.square.square99_loop0.body, if_neg finished, spec_ok]
    simpa [final_count, denote] using arithmetic

set_option backward.isDefEq.respectTransparency false in
/-- The actual outer loop threads the identical borrowed input and accumulates
its full schoolbook square from any state satisfying the prefix invariant. -/
theorem outer_loop_spec (input : reference.Register 99#usize)
    (initial : Array Std.U64 198#usize) (start : Std.Usize) (start_bound : start.val ≤ 99)
    (initial_exact : value initial.val 198 = denote input * value input.limbs.val start.val)
    (initial_zero : ZeroSuffix initial (start.val + 99)) :
    reference.square.square99_loop0 input initial start ⦃ returned =>
      value returned.val 198 = denote input * denote input ⦄ := by
  unfold reference.square.square99_loop0
  exact loop.spec_decr_nat outerMeasure (OuterInvariant input)
    (fun returned => value returned.val 198 = denote input * denote input)
    (fun (source, words, first) => reference.square.square99_loop0.body source words first)
    (input, initial, start) (by
      rintro ⟨source, words, first⟩ valid
      obtain ⟨flow, called, property⟩ := spec_imp_exists
        (outer_step_spec input (source, words, first) valid)
      simp! only [Prod.fst, Prod.snd, called, spec_ok]
      cases flow <;> exact property)
    ⟨rfl, start_bound, initial_exact, initial_zero⟩

/-- Totality and exactness of the actual public source call for every input. -/
theorem square99_spec (input : reference.Register 99#usize) :
    reference.square.square99 input ⦃ returned => denote returned = denote input * denote input ⦄ := by
  have empty : value (Array.repeat 198#usize 0#u64).val 198 = 0 :=
    Navier.SourceProofs.Tolerance.value_repeat_zero 198 (by decide)
  have initial_exact : value (Array.repeat 198#usize 0#u64).val 198 =
      denote input * value input.limbs.val (0#usize : Std.Usize).val := by
    simpa only [show (0#usize : Std.Usize).val = 0 by scalar_tac,
      value_zero, Nat.mul_zero] using empty
  have initial_zero : ZeroSuffix (Array.repeat 198#usize 0#u64) ((0#usize : Std.Usize).val + 99) := by
    intro position _
    exact zero_suffix_repeat position (by omega)
  obtain ⟨digits, called, arithmetic⟩ := spec_imp_exists
    (outer_loop_spec input (Array.repeat 198#usize 0#u64) 0#usize (by decide)
      initial_exact initial_zero)
  simp only [reference.square.square99, called, bind_tc_ok, spec_ok]
  simpa [denote] using arithmetic

theorem square99_total (input : reference.Register 99#usize) :
    ∃ returned, reference.square.square99 input = ok returned ∧
      denote returned = denote input * denote input ∧ denote returned < radix ^ 198 := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists (square99_spec input)
  refine ⟨returned, called, arithmetic, ?_⟩
  rw [arithmetic]
  exact square_capacity input

theorem square99_successful (input : reference.Register 99#usize)
    (returned : reference.Register 198#usize) (actual : reference.square.square99 input = ok returned) :
    denote returned = denote input * denote input := by
  have specification := square99_spec input
  simpa only [actual, spec_ok] using specification

end Navier.SourceProofs.Arithmetic.Square

/-- info: 'Navier.SourceProofs.Arithmetic.Square.arrayLimb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.arrayLimb

/-- info: 'Navier.SourceProofs.Arithmetic.Square.ZeroSuffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.ZeroSuffix

/-- info: 'Navier.SourceProofs.Arithmetic.Square.array_limb_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.array_limb_read

/-- info: 'Navier.SourceProofs.Arithmetic.Square.array_limb_set_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.array_limb_set_ne

/-- info: 'Navier.SourceProofs.Arithmetic.Square.array_set_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.array_set_value

/-- info: 'Navier.SourceProofs.Arithmetic.Square.array_value_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.array_value_succ

/-- info: 'Navier.SourceProofs.Arithmetic.Square.zero_suffix_set_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.zero_suffix_set_before

/-- info: 'Navier.SourceProofs.Arithmetic.Square.zero_suffix_set_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.zero_suffix_set_next

/-- info: 'Navier.SourceProofs.Arithmetic.Square.zero_suffix_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.zero_suffix_repeat

/-- info: 'Navier.SourceProofs.Arithmetic.Square.multiply_accumulate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.multiply_accumulate_bound

/-- info: 'Navier.SourceProofs.Arithmetic.Square.multiply_accumulate_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.multiply_accumulate_digit

/-- info: 'Navier.SourceProofs.Arithmetic.Square.square_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.square_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.Square.inner_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.inner_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Square.outer_body_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.outer_body_call

/-- info: 'Navier.SourceProofs.Arithmetic.Square.schoolbook_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.schoolbook_step

/-- info: 'Navier.SourceProofs.Arithmetic.Square.store_carry_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.store_carry_value

/-- info: 'Navier.SourceProofs.Arithmetic.Square.store_carry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.store_carry_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Square.OuterState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.OuterState

/-- info: 'Navier.SourceProofs.Arithmetic.Square.outerMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.outerMeasure

/-- info: 'Navier.SourceProofs.Arithmetic.Square.OuterInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.OuterInvariant

/-- info: 'Navier.SourceProofs.Arithmetic.Square.outer_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.outer_step_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Square.outer_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.outer_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Square.square99_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.square99_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Square.square99_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.square99_total

/-- info: 'Navier.SourceProofs.Arithmetic.Square.square99_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Square.square99_successful
