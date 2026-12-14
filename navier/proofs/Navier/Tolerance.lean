import Navier.Accumulation
import Navier.Word

/-! Exact inclusive comparison for the production integer kernel.
The validated policy wrapper and live word adapter remain separate boundaries.
-/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory Navier.SourceProofs.Accumulation

namespace Navier.SourceProofs.Tolerance

theorem multiply_add_bound (a b carry base : Nat)
    (ha : a < base) (hb : b < base) (hc : carry < base) :
    a * b + carry < base * base := by
  have upper := Nat.mul_le_mul (show a ≤ base - 1 by omega)
    (show b ≤ base - 1 by omega)
  have positive : 0 < base := by omega
  have predecessor : base - 1 + 1 = base := by omega
  nlinarith

theorem product_digit (limb factor : Std.U64) (carry : Std.U128)
    (small_carry : carry.val < radix) :
    ∃ wide next,
      (do
        let product ← core.convert.num.FromU128U64.from limb *
          core.convert.num.FromU128U64.from factor
        product + carry) = ok wide ∧
      wide >>> 64#i32 = ok next ∧
      (UScalar.cast .U64 wide).val + next.val * radix =
        limb.val * factor.val + carry.val ∧
      next.val < radix := by
  have bounded := multiply_add_bound limb.val factor.val carry.val radix
    limb.bv.isLt factor.bv.isLt small_carry
  obtain ⟨product, product_eq, product_value⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := core.convert.num.FromU128U64.from limb)
      (y := core.convert.num.FromU128U64.from factor) (by
        simp only [core.convert.num.FromU128U64.from_val_eq]
        change limb.val * factor.val + carry.val < 2 ^ 128 at bounded
        scalar_tac))
  have product_nat : product.val = limb.val * factor.val := by
    simpa only [core.convert.num.FromU128U64.from_val_eq] using product_value
  obtain ⟨wide, wide_eq, wide_value⟩ := spec_imp_exists
    (Std.U128.add_spec (x := product) (y := carry) (by
      change limb.val * factor.val + carry.val < 2 ^ 128 at bounded
      scalar_tac))
  obtain ⟨next, next_eq, next_value, _⟩ := spec_imp_exists
    (Std.U128.ShiftRight_IScalar_spec wide 64#i32 (by decide) (by decide))
  have next_nat : next.val = wide.val / radix := by
    simpa [Nat.shiftRight_eq_div_pow, radix] using next_value
  have low_nat : (UScalar.cast .U64 wide).val = wide.val % radix := by
    simp [UScalar.cast_val_eq, radix]
  refine ⟨wide, next, ?_, next_eq, ?_, ?_⟩
  · simp only [product_eq, bind_tc_ok, wide_eq]
  · rw [low_nat, next_nat, Nat.mul_comm (wide.val / radix), Nat.mod_add_div,
      wide_value, product_nat]
  · rw [next_nat]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
    simpa only [wide_value, product_nat] using bounded

theorem product_loop_spec (words : NavierSource.inventory.ScaledInventory)
    (factor : Std.U64) (initial : Array Std.U64 34#usize) :
    NavierSource.inventory.ScaledInventory.product_within_loop
      words factor initial 0#u128 0#usize ⦃ returned =>
        value returned.1.val 33 + returned.2.val * radix ^ 33 =
          value words.val 33 * factor.val ∧ returned.2.val < radix ⦄ := by
  unfold NavierSource.inventory.ScaledInventory.product_within_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, index) => 33 - index.val)
    (inv := fun (source, product, carry, index) => source = words ∧ index.val ≤ 33 ∧
      value product.val index.val + carry.val * radix ^ index.val =
        value words.val index.val * factor.val ∧ carry.val < radix)
    (post := fun returned => value returned.1.val 33 + returned.2.val * radix ^ 33 =
      value words.val 33 * factor.val ∧ returned.2.val < radix)
    (body := fun (source, product, carry, index) =>
      NavierSource.inventory.ScaledInventory.product_within_loop.body
        factor source product carry index)
    (x := (words, initial, 0#u128, 0#usize))
  · intro state invariant
    rcases state with ⟨source, product, carry, index⟩
    rcases invariant with ⟨source_eq, bound, arithmetic, small_carry⟩
    dsimp only
    simp only [source_eq]
    by_cases inside : index.val < 33
    · have admitted : index < NavierSource.inventory.SUM_LIMBS := by
        simpa [NavierSource.inventory.SUM_LIMBS] using inside
      obtain ⟨limb, read_eq, limb_value⟩ := spec_imp_exists
        (Array.index_usize_spec words index (by simpa using inside))
      have digit : words.val[index.val]!.val = limb.val := by
        have h : index.val < words.val.length := by simpa using inside
        simp only [getElem!_pos words.val index.val h, limb_value]
      obtain ⟨wide, next_carry, wide_eq, carry_eq, exact_digit, next_small⟩ :=
        product_digit limb factor carry small_carry
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec product index (UScalar.cast .U64 wide) (by scalar_tac))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq :
          NavierSource.inventory.ScaledInventory.product_within_loop.body
            factor words product carry index =
          ok (.cont (words, product.set index (UScalar.cast .U64 wide), next_carry, next)) := by
        unfold NavierSource.inventory.ScaledInventory.product_within_loop.body
        simp! only [if_pos admitted, read_eq, bind_tc_ok, lift]
        rw [← bind_assoc_eq, wide_eq, bind_tc_ok]
        simp only [update_eq, bind_tc_ok, carry_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by trivial, by omega, ?_, next_small⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ (by scalar_tac), value_succ, digit, pow_succ]
      have scaled := congrArg (fun n => n * radix ^ index.val) exact_digit
      nlinarith only [arithmetic, scaled]
    · have finished : ¬index < NavierSource.inventory.SUM_LIMBS := by
        simpa [NavierSource.inventory.SUM_LIMBS] using inside
      have final_count : index.val = 33 := by omega
      unfold NavierSource.inventory.ScaledInventory.product_within_loop.body
      simp only [if_neg finished, spec_ok]
      simpa only [final_count] using And.intro arithmetic small_carry
  · simp [value_zero, radix]

theorem value_repeat_zero {N : Std.Usize} (count : Nat) (bounded : count ≤ N.val) :
    value (Array.repeat N 0#u64).val count = 0 := by
  induction count with
  | zero => exact value_zero _
  | succ n ih =>
    rw [value_succ, ih (by omega)]
    have digit : (Array.repeat N 0#u64).val[n]! = 0#u64 := by
      simp [Array.repeat, show n < N.val by omega]
    rw [digit]
    simp

theorem two_limb_value {N : Std.Usize} (first second : Std.Usize) (low high : Std.U64)
    (first_bound : first.val < N.val) (second_bound : second.val < N.val)
    (distinct : first.val ≠ second.val) :
    value (((Array.repeat N 0#u64).set first low).set second high).val N.val =
      low.val * radix ^ first.val + high.val * radix ^ second.val := by
  let empty := Array.repeat N 0#u64
  have zero_first : empty.val[first.val]! = 0#u64 := by
    simp only [empty, Array.repeat_val, List.getElem!_replicate _ first_bound]
  have zero_second : (empty.set first low).val[second.val]! = 0#u64 := by
    have same : (empty.set first low).val[second.val]! = empty.val[second.val]! := by
      simpa only [Array.getElem!_Nat_eq] using
        Array.getElem!_Nat_set_ne empty first second.val low distinct
    rw [same]
    simp only [empty, Array.repeat_val, List.getElem!_replicate _ second_bound]
  have lower := value_set_weight empty first low N.val first_bound (Nat.le_refl _)
  have upper := value_set_weight (empty.set first low) second high N.val
    second_bound (Nat.le_refl _)
  have empty_value : value empty.val N.val = 0 := value_repeat_zero _ (Nat.le_refl _)
  have zero : (0#u64 : Std.U64).val = 0 := by simp
  simp only [zero_first, zero_second, empty_value, zero, Nat.zero_mul,
    Nat.add_zero, Nat.zero_add] at lower upper
  exact upper.trans (congrArg (fun n => n + high.val * radix ^ second.val) lower)

theorem shifted_bound_value (bound low high : Std.U64)
    (low_value : low.val = (bound.val * 2 ^ 50) % radix)
    (high_value : high.val = bound.val / 2 ^ 14) :
    value (((Array.repeat 34#usize 0#u64).set 16#usize low).set 17#usize high).val 34 =
      bound.val * 2 ^ 1074 := by
  have assembled := two_limb_value (N := 34#usize) 16#usize 17#usize low high
    (by decide) (by decide) (by decide)
  have index16 : (16#usize : Std.Usize).val = 16 := by simp
  have index17 : (17#usize : Std.Usize).val = 17 := by simp
  have count : (34#usize : Std.Usize).val = 34 := by simp
  simp only [index16, index17, count, low_value, high_value] at assembled
  have split := Word.scaled_limb_split bound.val 16 50 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at split
  exact assembled.trans split

theorem product_within_spec (words : NavierSource.inventory.ScaledInventory)
    (factor bound : Std.U64) :
    NavierSource.inventory.ScaledInventory.product_within words factor bound
      ⦃ accepted => accepted = decide (value words.val 33 * factor.val ≤ bound.val * 2 ^ 1074) ⦄ := by
  have offset : 1074#i32 % 64#i32 = ok 50#i32 := by rfl
  have position : 1074#usize / 64#usize = ok 16#usize := by
    obtain ⟨result, equation, exact_value⟩ := spec_imp_exists
      (Std.Usize.div_spec 1074#usize (y := 64#usize) (by decide))
    have result_eq : result = 16#usize := by scalar_tac
    simpa only [result_eq] using equation
  have inverse : 64#i32 - 50#i32 = ok 14#i32 := by rfl
  have next : 16#usize + 1#usize = ok 17#usize := by
    obtain ⟨result, equation, exact_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := 16#usize) (y := 1#usize) (by scalar_tac))
    have result_eq : result = 17#usize := by scalar_tac
    simpa only [result_eq] using equation
  obtain ⟨⟨product, carry⟩, multiplied, exact_product, carry_bound⟩ := spec_imp_exists
    (product_loop_spec words factor (Array.repeat 34#usize 0#u64))
  have carry_value : (UScalar.cast .U64 carry).val = carry.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact carry_bound
  obtain ⟨complete, complete_eq, complete_value⟩ := spec_imp_exists
    (Array.update_spec product 33#usize (UScalar.cast .U64 carry) (by scalar_tac))
  subst complete
  have full_value : value (product.set 33#usize (UScalar.cast .U64 carry)).val 34 =
      value words.val 33 * factor.val := by
    have final := value_set_next product 33#usize (UScalar.cast .U64 carry) (by scalar_tac)
    change value (product.set 33#usize (UScalar.cast .U64 carry)).val 34 =
      value product.val 33 + (UScalar.cast .U64 carry).val * radix ^ 33 at final
    rw [final, carry_value]
    exact exact_product
  obtain ⟨low, low_eq, low_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftLeft_IScalar_spec bound 50#i32 (by decide) (by decide))
  obtain ⟨high, high_eq, high_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec bound 14#i32 (by decide) (by decide))
  have low_nat : low.val = (bound.val * 2 ^ 50) % radix := by
    simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
  have high_nat : high.val = bound.val / 2 ^ 14 := by
    simpa [Nat.shiftRight_eq_div_pow] using high_value
  obtain ⟨first, first_eq, first_value⟩ := spec_imp_exists
    (Array.update_spec (Array.repeat 34#usize 0#u64) 16#usize low (by decide))
  subst first
  obtain ⟨threshold, threshold_eq, threshold_value⟩ := spec_imp_exists
    (Array.update_spec ((Array.repeat 34#usize 0#u64).set 16#usize low)
      17#usize high (by scalar_tac))
  subst threshold
  have threshold_value := shifted_bound_value bound low high low_nat high_nat
  obtain ⟨order, compared, order_value⟩ := spec_imp_exists
    (compare_spec (product.set 33#usize (UScalar.cast .U64 carry))
      (((Array.repeat 34#usize 0#u64).set 16#usize low).set 17#usize high))
  unfold NavierSource.inventory.ScaledInventory.product_within
  simp! only [multiplied, bind_tc_ok, lift, NavierSource.inventory.SUM_LIMBS,
    complete_eq, offset, position, low_eq, first_eq, inverse, next, high_eq,
    threshold_eq, compared]
  have width : (34#usize : Std.Usize).val = 34 := by simp
  simp only [width, full_value, threshold_value] at order_value
  cases order with
  | lt =>
    change true = decide (value words.val 33 * factor.val ≤ bound.val * 2 ^ 1074)
    exact (decide_eq_true (Nat.le_of_lt order_value)).symm
  | eq =>
    change true = decide (value words.val 33 * factor.val ≤ bound.val * 2 ^ 1074)
    exact (decide_eq_true (Nat.le_of_eq order_value)).symm
  | gt =>
    change false = decide (value words.val 33 * factor.val ≤ bound.val * 2 ^ 1074)
    exact (decide_eq_false (Nat.not_le_of_gt order_value)).symm

theorem product_within_ordinary (words : NavierSource.inventory.ScaledInventory)
    (factor bound : Std.U64) :
    ∃ accepted, NavierSource.inventory.ScaledInventory.product_within words factor bound =
      ok accepted ∧
      accepted = decide (value words.val 33 * factor.val ≤ bound.val * 2 ^ 1074) :=
  spec_imp_exists (product_within_spec words factor bound)

theorem product_within_eq (words : NavierSource.inventory.ScaledInventory)
    (factor bound : Std.U64) :
    NavierSource.inventory.ScaledInventory.product_within words factor bound =
      ok (decide (value words.val 33 * factor.val ≤ bound.val * 2 ^ 1074)) := by
  obtain ⟨accepted, called, exact_value⟩ := product_within_ordinary words factor bound
  simpa only [exact_value] using called

theorem product_within_true_iff (words : NavierSource.inventory.ScaledInventory)
    (factor bound : Std.U64) :
    NavierSource.inventory.ScaledInventory.product_within words factor bound = ok true ↔
      value words.val 33 * factor.val ≤ bound.val * 2 ^ 1074 := by
  simp only [product_within_eq, Result.ok.injEq, decide_eq_true_eq]

theorem product_within_false_iff (words : NavierSource.inventory.ScaledInventory)
    (factor bound : Std.U64) :
    NavierSource.inventory.ScaledInventory.product_within words factor bound = ok false ↔
      bound.val * 2 ^ 1074 < value words.val 33 * factor.val := by
  simp only [product_within_eq, Result.ok.injEq, decide_eq_false_iff_not, Nat.not_le]

theorem product_within_equality (words : NavierSource.inventory.ScaledInventory)
    (factor bound : Std.U64)
    (equal : value words.val 33 * factor.val = bound.val * 2 ^ 1074) :
    NavierSource.inventory.ScaledInventory.product_within words factor bound = ok true :=
  (product_within_true_iff words factor bound).mpr (Nat.le_of_eq equal)

theorem product_within_zero_factor (words : NavierSource.inventory.ScaledInventory)
    (bound : Std.U64) :
    NavierSource.inventory.ScaledInventory.product_within words 0#u64 bound = ok true := by
  apply (product_within_true_iff words 0#u64 bound).mpr
  change value words.val 33 * 0 ≤ bound.val * 2 ^ 1074
  rw [Nat.mul_zero]
  exact Nat.zero_le _

theorem product_within_zero_bound (words : NavierSource.inventory.ScaledInventory)
    (factor : Std.U64) (positive : 0 < factor.val) :
    NavierSource.inventory.ScaledInventory.product_within words factor 0#u64 = ok true ↔
      value words.val 33 = 0 := by
  rw [product_within_true_iff]
  have zero : (0#u64 : Std.U64).val = 0 := by simp
  simp only [zero, Nat.zero_mul, Nat.le_zero, Nat.mul_eq_zero]
  simp [Nat.ne_of_gt positive]

theorem rational_le_iff (drift numerator denominator scale : Nat)
    (denominator_positive : 0 < denominator) (scale_positive : 0 < scale) :
    (drift : ℚ) / scale ≤ (numerator : ℚ) / denominator ↔
      drift * denominator ≤ numerator * scale := by
  have denominator_q : (0 : ℚ) < denominator := by exact_mod_cast denominator_positive
  have scale_q : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  rw [div_le_div_iff₀ scale_q denominator_q]
  exact_mod_cast (Iff.rfl : drift * denominator ≤ numerator * scale ↔
    drift * denominator ≤ numerator * scale)

set_option exponentiation.threshold 1074 in
theorem product_within_rational (words : NavierSource.inventory.ScaledInventory)
    (denominator numerator : Std.U64) (positive : 0 < denominator.val) :
    NavierSource.inventory.ScaledInventory.product_within words denominator numerator = ok true ↔
      (value words.val 33 : ℚ) / (2 ^ 1074 : Nat) ≤ (numerator.val : ℚ) / denominator.val := by
  exact (product_within_true_iff words denominator numerator).trans
    (rational_le_iff (value words.val 33) numerator.val denominator.val (2 ^ 1074)
      positive (Nat.two_pow_pos 1074)).symm

theorem difference_within_eq (left right : NavierSource.inventory.ScaledInventory)
    (denominator numerator : Std.U64) :
    (do
      let drift ← NavierSource.inventory.ScaledInventory.difference left right
      NavierSource.inventory.ScaledInventory.product_within drift denominator numerator) =
      ok (decide (Nat.dist (value left.val 33) (value right.val 33) * denominator.val ≤
        numerator.val * 2 ^ 1074)) := by
  obtain ⟨drift, difference_eq, exact_difference⟩ := difference_ordinary left right
  simp only [difference_eq, bind_tc_ok, product_within_eq, exact_difference]

end Navier.SourceProofs.Tolerance

/-- info: 'Navier.SourceProofs.Tolerance.multiply_add_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.multiply_add_bound
/-- info: 'Navier.SourceProofs.Tolerance.product_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_digit
/-- info: 'Navier.SourceProofs.Tolerance.product_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_loop_spec
/-- info: 'Navier.SourceProofs.Tolerance.value_repeat_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.value_repeat_zero
/-- info: 'Navier.SourceProofs.Tolerance.two_limb_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.two_limb_value
/-- info: 'Navier.SourceProofs.Tolerance.shifted_bound_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.shifted_bound_value
/-- info: 'Navier.SourceProofs.Tolerance.product_within_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_spec
/-- info: 'Navier.SourceProofs.Tolerance.product_within_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_ordinary
/-- info: 'Navier.SourceProofs.Tolerance.product_within_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_eq
/-- info: 'Navier.SourceProofs.Tolerance.product_within_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_true_iff
/-- info: 'Navier.SourceProofs.Tolerance.product_within_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_false_iff
/-- info: 'Navier.SourceProofs.Tolerance.product_within_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_equality
/-- info: 'Navier.SourceProofs.Tolerance.product_within_zero_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_zero_factor
/-- info: 'Navier.SourceProofs.Tolerance.product_within_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_zero_bound
/-- info: 'Navier.SourceProofs.Tolerance.rational_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.rational_le_iff
/-- info: 'Navier.SourceProofs.Tolerance.product_within_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.product_within_rational
/-- info: 'Navier.SourceProofs.Tolerance.difference_within_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Tolerance.difference_within_eq
