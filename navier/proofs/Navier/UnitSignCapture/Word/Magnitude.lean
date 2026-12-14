import Navier.UnitSignCapture.Word.Limbs

/-! Addition and subtraction of magnitudes by carry and borrow loops. The digit equations are
those of `Navier.SourceProofs.Inventory.subtract_digit`, here with the emitted `bool` cast. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture

set_option autoImplicit false

theorem cast_bool_val (c : Bool) : (UScalar.cast_fromBool .U64 c).val = c.toNat :=
  UScalar.cast_fromBool_val_eq .U64 c

/-- One digit of the carry loop: the sum digit and the outgoing carry at its weight. -/
theorem add_digit (x y : U64) (carry : Bool) :
    let first := core.num.U64.overflowing_add x y
    let second := core.num.U64.overflowing_add first.1 (UScalar.cast_fromBool .U64 carry)
    second.1.val + (first.2 || second.2).toNat * radix = x.val + y.val + carry.toNat := by
  intro first second
  have first_spec := core.num.U64.overflowing_add_eq x y
  have second_spec := core.num.U64.overflowing_add_eq first.1
    (UScalar.cast_fromBool .U64 carry)
  simp only [UScalar.size_UScalarTyU64, U64.size, U64.numBits,
    UScalar.max] at first_spec second_spec
  change (if x.val + y.val > 2 ^ 64 - 1 then first.1.val + 2 ^ 64 = x.val + y.val ∧
      first.2 = true else first.1.val = x.val + y.val ∧ first.2 = false) at first_spec
  change (if first.1.val + (UScalar.cast_fromBool .U64 carry).val > 2 ^ 64 - 1 then
      second.1.val + 2 ^ 64 = first.1.val + (UScalar.cast_fromBool .U64 carry).val ∧
        second.2 = true
    else second.1.val = first.1.val + (UScalar.cast_fromBool .U64 carry).val ∧
      second.2 = false) at second_spec
  rw [cast_bool_val] at second_spec
  have xBound := digit_lt x
  have yBound := digit_lt y
  have carryBound : carry.toNat ≤ 1 := by cases carry <;> decide
  have hr : radix = 18446744073709551616 := by norm_num
  split_ifs at first_spec <;> split_ifs at second_spec <;>
    obtain ⟨first_value, first_carry⟩ := first_spec <;>
    obtain ⟨second_value, second_carry⟩ := second_spec <;>
    simp only [first_carry, second_carry, Bool.or_true, Bool.or_false,
      Bool.toNat_true, Bool.toNat_false, zero_mul, one_mul] <;> omega

/-- One digit of the borrow loop. -/
theorem sub_digit (x y : U64) (borrow : Bool) :
    let first := core.num.U64.overflowing_sub x y
    let second := core.num.U64.overflowing_sub first.1 (UScalar.cast_fromBool .U64 borrow)
    second.1.val + y.val + borrow.toNat = x.val + (first.2 || second.2).toNat * radix := by
  intro first second
  have first_spec := core.num.U64.overflowing_sub_eq x y
  have second_spec := core.num.U64.overflowing_sub_eq first.1
    (UScalar.cast_fromBool .U64 borrow)
  simp only [UScalar.size_UScalarTyU64, U64.size, U64.numBits] at first_spec second_spec
  change (if x.val < y.val then first.1.val + y.val = x.val + 2 ^ 64 ∧ first.2 = true
    else first.1.val = x.val - y.val ∧ first.2 = false) at first_spec
  change (if first.1.val < (UScalar.cast_fromBool .U64 borrow).val then
      second.1.val + (UScalar.cast_fromBool .U64 borrow).val = first.1.val + 2 ^ 64 ∧
        second.2 = true
    else second.1.val = first.1.val - (UScalar.cast_fromBool .U64 borrow).val ∧
      second.2 = false) at second_spec
  rw [cast_bool_val] at second_spec
  have yBound := digit_lt y
  have borrowBound : borrow.toNat ≤ 1 := by cases borrow <;> decide
  have hr : radix = 18446744073709551616 := by norm_num
  split_ifs at first_spec <;> split_ifs at second_spec <;>
    obtain ⟨first_value, first_borrow⟩ := first_spec <;>
    obtain ⟨second_value, second_borrow⟩ := second_spec <;>
    simp only [first_borrow, second_borrow, Bool.or_true, Bool.or_false,
      Bool.toNat_true, Bool.toNat_false, zero_mul, one_mul] <;> omega

/-- The carry loop: the sum digits and the final carry hold `a + b` at their weights. -/
theorem magnitude_add_loop_spec (a b : Limbs) :
    kernel.magnitude_add_loop a b (Array.repeat 35#usize 0#u64) false 0#usize
      ⦃ r => value r.1.val 35 + r.2.toNat * radix ^ 35 = mag a + mag b ⦄ := by
  unfold kernel.magnitude_add_loop
  apply loop.spec_decr_nat
    (measure := fun state : Limbs × Bool × Usize => 35 - state.2.2.val)
    (inv := fun state : Limbs × Bool × Usize => state.2.2.val ≤ 35 ∧
      value state.1.val state.2.2.val + state.2.1.toNat * radix ^ state.2.2.val =
        value a.val state.2.2.val + value b.val state.2.2.val)
  · rintro ⟨out, c, index⟩ ⟨bounded, equation⟩
    dsimp only at bounded equation
    simp only [kernel.magnitude_add_loop.body, limbs_N]
    by_cases running : index < 35#usize
    · rw [if_pos running]
      have inside : index.val < 35 := by scalar_tac
      simp only [read_limb a index inside, read_limb b index inside, bind_tc_ok, lift]
      have digit := add_digit a.val[index.val]! b.val[index.val]! c
      rcases firstEq : core.num.U64.overflowing_add a.val[index.val]! b.val[index.val]! with
        ⟨low, firstCarry⟩
      rcases secondEq : core.num.U64.overflowing_add low (UScalar.cast_fromBool .U64 c) with
        ⟨low1, secondCarry⟩
      simp only [firstEq, secondEq] at digit
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = index.val + 1 := by scalar_tac
      have carryIs : (if firstCarry = true then ok true else ok secondCarry : Result Bool) =
          ok (firstCarry || secondCarry) := by cases firstCarry <;> rfl
      simp! only [secondEq, write_limb out index low1 inside, carryIs, nextCall, bind_tc_ok,
        spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [nextIs, Array.set_val_eq,
        value_set_next out.val index.val low1 (by rw [out.length_eq]; exact inside),
        value_succ a.val, value_succ b.val, pow_succ]
      have scaled := congrArg (fun n => n * radix ^ index.val) digit
      simp only [add_mul] at scaled
      nlinarith [scaled, equation]
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : index.val = 35 := by scalar_tac
      rw [finished] at equation
      exact equation
  · refine ⟨by simp, ?_⟩
    simp [value_zero]

/-- `magnitude_add` returns the sum below `2^2240`, and `none` exactly at and above it. -/
theorem magnitude_add_spec (a b : Limbs) :
    kernel.magnitude_add a b ⦃ o => match o with
      | none => radix ^ 35 ≤ mag a + mag b
      | some s => mag s = mag a + mag b ⦄ := by
  unfold kernel.magnitude_add
  apply spec_bind (magnitude_add_loop_spec a b)
  rintro ⟨sum, carry⟩ post
  dsimp only at post
  cases carry with
  | true =>
    simp! only [↓reduceIte, spec_ok]
    simp only [Bool.toNat_true, one_mul] at post
    omega
  | false =>
    simp! only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    simp only [Bool.toNat_false, zero_mul, add_zero] at post
    exact post

/-- The borrow loop: the difference digits and the final borrow balance `a − b`. -/
theorem magnitude_sub_loop_spec (a b : Limbs) :
    kernel.magnitude_sub_loop a b (Array.repeat 35#usize 0#u64) false 0#usize
      ⦃ d => ∃ borrow : Bool, value d.val 35 + mag b = mag a + borrow.toNat * radix ^ 35 ⦄ := by
  unfold kernel.magnitude_sub_loop
  apply loop.spec_decr_nat
    (measure := fun state : Limbs × Bool × Usize => 35 - state.2.2.val)
    (inv := fun state : Limbs × Bool × Usize => state.2.2.val ≤ 35 ∧
      value state.1.val state.2.2.val + value b.val state.2.2.val =
        value a.val state.2.2.val + state.2.1.toNat * radix ^ state.2.2.val)
  · rintro ⟨out, borrow, index⟩ ⟨bounded, equation⟩
    dsimp only at bounded equation
    simp only [kernel.magnitude_sub_loop.body, limbs_N]
    by_cases running : index < 35#usize
    · rw [if_pos running]
      have inside : index.val < 35 := by scalar_tac
      simp only [read_limb a index inside, read_limb b index inside, bind_tc_ok, lift]
      have digit := sub_digit a.val[index.val]! b.val[index.val]! borrow
      rcases firstEq : core.num.U64.overflowing_sub a.val[index.val]! b.val[index.val]! with
        ⟨low, firstBorrow⟩
      rcases secondEq : core.num.U64.overflowing_sub low (UScalar.cast_fromBool .U64 borrow)
        with ⟨low1, secondBorrow⟩
      simp only [firstEq, secondEq] at digit
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = index.val + 1 := by scalar_tac
      have borrowIs : (if firstBorrow = true then ok true else ok secondBorrow : Result Bool) =
          ok (firstBorrow || secondBorrow) := by cases firstBorrow <;> rfl
      simp! only [secondEq, write_limb out index low1 inside, borrowIs, nextCall, bind_tc_ok,
        spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [nextIs, Array.set_val_eq,
        value_set_next out.val index.val low1 (by rw [out.length_eq]; exact inside),
        value_succ a.val, value_succ b.val, pow_succ]
      have scaled := congrArg (fun n => n * radix ^ index.val) digit
      simp only [add_mul] at scaled
      nlinarith [scaled, equation]
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : index.val = 35 := by scalar_tac
      rw [finished] at equation
      exact ⟨_, equation⟩
  · refine ⟨by simp, ?_⟩
    simp [value_zero]

/-- For `mag b ≤ mag a`, `magnitude_sub` returns the difference. -/
theorem magnitude_sub_spec (a b : Limbs) (ordered : mag b ≤ mag a) :
    kernel.magnitude_sub a b ⦃ d => mag d + mag b = mag a ⦄ := by
  unfold kernel.magnitude_sub
  apply spec_mono (magnitude_sub_loop_spec a b)
  rintro d ⟨borrow, equation⟩
  have small : value d.val 35 < radix ^ 35 := prefix_bound d.val 35
  cases borrow with
  | true =>
    simp only [Bool.toNat_true, one_mul] at equation
    omega
  | false =>
    simp only [Bool.toNat_false, zero_mul, add_zero] at equation
    exact equation

end Navier.UnitSignCapture
