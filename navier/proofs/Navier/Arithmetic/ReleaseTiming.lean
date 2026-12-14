import Navier.Arithmetic.ReleaseTimeWindow
import Navier.Arithmetic.HistoryAddition
import Navier.Arithmetic.Subtract
import Navier.Arithmetic.Magnitude
import Navier.Arithmetic.DecodedProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Basic

/-! Source-backed release displacement and amount charge on the `2⁻⁴²⁹⁷` lattice. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic.DecodedProduct

namespace Navier.SourceProofs.Arithmetic.ReleaseTiming

set_option exponentiation.threshold 16384

local instance : Inhabited binary64.Nonnegative := ⟨⟨0#u64, 0#usize⟩⟩

theorem at_or_after_spec (time cut : reference.history.ElapsedTime) :
    reference.history.release_time.at_or_after time cut ⦃ returned =>
      returned = true ↔ denote cut ≤ denote time ⦄ := by
  obtain ⟨order, called, ordered⟩ := spec_imp_exists (compare_spec time cut)
  unfold reference.history.release_time.at_or_after
  rw [called, bind_tc_ok]
  cases order <;> simp_all [Ordered, denote]
  omega

theorem maximum_displacement_spec (lower nominal upper : reference.history.ElapsedTime) :
    reference.history.release_time.maximum_displacement lower nominal upper ⦃ returned =>
      match returned with
      | none => denote nominal < denote lower ∨ denote upper < denote nominal
      | some result => denote lower ≤ denote nominal ∧ denote nominal ≤ denote upper ∧
          denote result = max (denote nominal - denote lower) (denote upper - denote nominal) ⦄ := by
  obtain ⟨first, first_call, first_order⟩ := spec_imp_exists (compare_spec nominal lower)
  change Ordered (denote nominal) (denote lower) first at first_order
  unfold reference.history.release_time.maximum_displacement
  rw [first_call, bind_tc_ok]
  cases first with
  | lt => exact Or.inl first_order
  | eq | gt =>
    have lower_le : denote lower ≤ denote nominal := by
      simp only [Ordered] at first_order
      omega
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨second, second_call, second_order⟩ := spec_imp_exists (compare_spec nominal upper)
    change Ordered (denote nominal) (denote upper) second at second_order
    rw [second_call, bind_tc_ok]
    cases second with
    | gt => exact Or.inr second_order
    | lt | eq =>
      have upper_le : denote nominal ≤ denote upper := by
        simp only [Ordered] at second_order
        omega
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨left, left_call, left_exact⟩ := spec_imp_exists (subtract_exact nominal lower lower_le)
      obtain ⟨right, right_call, right_exact⟩ := spec_imp_exists (subtract_exact upper nominal upper_le)
      have left_value : denote left = denote nominal - denote lower := by omega
      have right_value : denote right = denote upper - denote nominal := by omega
      obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec left right)
      change Ordered (denote left) (denote right) order at ordered
      rw [clone_spec, bind_tc_ok, left_call, bind_tc_ok, clone_spec, bind_tc_ok,
        right_call, bind_tc_ok, compared, bind_tc_ok]
      cases order <;> simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
      all_goals refine ⟨lower_le, upper_le, ?_⟩
      all_goals simp only [Ordered] at ordered
      · rw [← left_value, ← right_value, max_eq_right (by omega)]
      · rw [← left_value, ← right_value, max_eq_right (by omega)]
      · rw [← left_value, ← right_value, max_eq_left (by omega)]

theorem maximum_displacement_inside (lower nominal upper : reference.history.ElapsedTime)
    (left : denote lower ≤ denote nominal) (right : denote nominal ≤ denote upper) :
    ∃ displacement, reference.history.release_time.maximum_displacement lower nominal upper =
        ok (some displacement) ∧
      denote displacement = max (denote nominal - denote lower) (denote upper - denote nominal) := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists (maximum_displacement_spec lower nominal upper)
  cases returned with
  | some result => exact ⟨result, called, sound.2.2⟩
  | none => simp only at sound; omega

theorem maximum_displacement_outside (lower nominal upper : reference.history.ElapsedTime)
    (outside : denote nominal < denote lower ∨ denote upper < denote nominal) :
    reference.history.release_time.maximum_displacement lower nominal upper = ok none := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists (maximum_displacement_spec lower nominal upper)
  cases returned with
  | none => exact called
  | some result => simp only at sound; omega

theorem place_loop_spec {SOURCE TARGET : Std.Usize} (source : reference.Register SOURCE)
    (shift : Std.Usize) (initial : Array Std.U64 TARGET) :
    reference.history.place_loop0 source shift initial 0#usize ⦃ returned =>
      value returned.val TARGET.val = denote source * 2 ^ shift.val % radix ^ TARGET.val ⦄ := by
  unfold reference.history.place_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, index) => TARGET.val - index.val)
    (inv := fun (words, index) => index.val ≤ TARGET.val ∧
      value words.val index.val = denote source * 2 ^ shift.val % radix ^ index.val)
    (post := fun returned =>
      value returned.val TARGET.val = denote source * 2 ^ shift.val % radix ^ TARGET.val)
    (body := fun (words, index) => reference.history.place_loop0.body source shift words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < TARGET.val
    · have admitted : index < TARGET := by simpa using inside
      obtain ⟨limb, read_eq, digit⟩ := spec_imp_exists (shifted_limb_spec source shift index)
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by simpa using inside))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : reference.history.place_loop0.body source shift words index =
          ok (.cont (words.set index limb, next)) := by
        simp [reference.history.place_loop0.body, admitted, read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ inside, arithmetic, digit, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ index.val) (b := radix)
          (x := denote source * 2 ^ shift.val)).symm
    · have finished : ¬index < TARGET := by simpa using inside
      have final_count : index.val = TARGET.val := by omega
      simp only [reference.history.place_loop0.body, if_neg finished, spec_ok]
      simpa only [final_count] using arithmetic
  · simp [value_zero, Nat.mod_one]

theorem place_loop1_spec {SOURCE TARGET : Std.Usize} (source : reference.Register SOURCE)
    (shift : Std.Usize) (initial : Array Std.U64 TARGET) :
    reference.history.place_loop1 source shift initial 0#usize ⦃ returned =>
      value returned.val TARGET.val = denote source * 2 ^ shift.val % radix ^ TARGET.val ⦄ := by
  exact place_loop_spec source shift initial

private theorem shifted_fits {number top shift width : Nat}
    (upper : number < 2 ^ (top + 1)) (inside : top + shift < 64 * width) :
    number * 2 ^ shift < radix ^ width := by
  calc
    _ < 2 ^ (top + 1) * 2 ^ shift := Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos _)
    _ = 2 ^ (top + 1 + shift) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (64 * width) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = radix ^ width := by simp only [radix, pow_mul]

private theorem shifted_exhausted {number top shift width : Nat}
    (lower : 2 ^ top ≤ number) (outside : 64 * width ≤ top + shift) :
    radix ^ width ≤ number * 2 ^ shift := by
  calc
    _ = 2 ^ (64 * width) := by simp only [radix, pow_mul]
    _ ≤ 2 ^ (top + shift) := Nat.pow_le_pow_right (by decide) outside
    _ = 2 ^ top * 2 ^ shift := pow_add _ _ _
    _ ≤ number * 2 ^ shift := Nat.mul_le_mul_right _ lower

theorem place_spec {SOURCE TARGET : Std.Usize} (source : reference.Register SOURCE)
    (shift : Std.Usize) (quantity : reference.history.HistoryQuantity)
    (source_width : SOURCE.val ≤ 132) (target_width : TARGET.val ≤ 132) :
    reference.history.place TARGET source shift quantity ⦃ returned =>
      match returned with
      | .Ok result => denote result = denote source * 2 ^ shift.val ∧
          denote source * 2 ^ shift.val < radix ^ TARGET.val
      | .Err error => error = .Capacity quantity ∧
          radix ^ TARGET.val ≤ denote source * 2 ^ shift.val ⦄ := by
  obtain ⟨position, scanned, classified⟩ := spec_imp_exists (highest_bit_spec source)
  unfold reference.history.place
  rw [scanned, bind_tc_ok]
  cases position with
  | none =>
    obtain ⟨words, filled, arithmetic⟩ := spec_imp_exists
      (place_loop_spec source shift (Array.repeat TARGET 0#u64))
    have fits : denote source * 2 ^ shift.val < radix ^ TARGET.val := by
      simp only [HighestBit] at classified
      rw [classified, zero_mul]
      exact Nat.pow_pos (by decide)
    rw [Nat.mod_eq_of_lt fits] at arithmetic
    simp only [filled, bind_tc_ok, from_limbs_spec, spec_ok]
    exact ⟨arithmetic, fits⟩
  | some position =>
    obtain ⟨limb_bound, bit_bound, lower, upper⟩ := classified
    have cast_value : (UScalar.cast .Usize position.bit).val = position.bit.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      scalar_tac
    obtain ⟨limb, multiplied, limb_value⟩ := spec_imp_exists
      (Std.Usize.mul_spec (x := position.limb) (y := 64#usize) (by scalar_tac))
    obtain ⟨last, added, last_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := limb) (y := UScalar.cast .Usize position.bit) (by scalar_tac))
    have last_count : last.val = 64 * position.limb.val + position.bit.val := by scalar_tac
    simp only [bit_position_limb, bind_tc_ok, multiplied, bit_position_bit, lift, added]
    have checked := Usize.checked_add_bv_spec last shift
    cases check_call : Usize.checked_add last shift with
    | none =>
      rw [check_call] at checked
      simp only [bind_tc_ok]
      refine ⟨rfl, shifted_exhausted lower ?_⟩
      have max_bound : 64 * TARGET.val ≤ Usize.max := by scalar_tac
      omega
    | some next =>
      rw [check_call] at checked
      obtain ⟨width, width_call, width_value⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := TARGET) (y := 64#usize) (by scalar_tac))
      have width_count : width.val = 64 * TARGET.val := by scalar_tac
      simp only [bind_tc_ok, width_call]
      simp only [decide_eq_true_eq]
      by_cases outside : next ≥ width
      · rw [if_pos outside]
        refine ⟨rfl, shifted_exhausted lower ?_⟩
        have := (UScalar.le_equiv _ _).mp outside
        omega
      · have inside : next.val < width.val := by scalar_tac
        have fits : denote source * 2 ^ shift.val < radix ^ TARGET.val :=
          shifted_fits upper (by omega)
        obtain ⟨words, filled, arithmetic⟩ := spec_imp_exists
          (place_loop1_spec source shift (Array.repeat TARGET 0#u64))
        rw [if_neg outside, filled, bind_tc_ok, from_limbs_spec]
        rw [Nat.mod_eq_of_lt fits] at arithmetic
        exact ⟨arithmetic, fits⟩

theorem place_success {SOURCE TARGET : Std.Usize} (source : reference.Register SOURCE)
    (shift : Std.Usize) (quantity : reference.history.HistoryQuantity)
    (source_width : SOURCE.val ≤ 132) (target_width : TARGET.val ≤ 132)
    (fits : denote source * 2 ^ shift.val < radix ^ TARGET.val) :
    ∃ result, reference.history.place TARGET source shift quantity = ok (.Ok result) ∧
      denote result = denote source * 2 ^ shift.val := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists
    (place_spec source shift quantity source_width target_width)
  cases returned with
  | Ok result => exact ⟨result, called, sound.1⟩
  | Err error => simp only at sound; omega

theorem place_refusal {SOURCE TARGET : Std.Usize} (source : reference.Register SOURCE)
    (shift : Std.Usize) (quantity : reference.history.HistoryQuantity)
    (source_width : SOURCE.val ≤ 132) (target_width : TARGET.val ≤ 132)
    (exhausted : radix ^ TARGET.val ≤ denote source * 2 ^ shift.val) :
    reference.history.place TARGET source shift quantity = ok (.Err (.Capacity quantity)) := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists
    (place_spec source shift quantity source_width target_width)
  cases returned with
  | Ok result => simp only at sound; omega
  | Err error => simpa only [sound.1] using called

private theorem mul_bound {a b m n : Nat} (left : a < 2 ^ m) (right : b < 2 ^ n) :
    a * b < 2 ^ (m + n) := by
  calc
    _ ≤ a * 2 ^ n := Nat.mul_le_mul_left _ right.le
    _ < 2 ^ m * 2 ^ n := Nat.mul_lt_mul_of_pos_right left (Nat.two_pow_pos _)
    _ = _ := (pow_add _ _ _).symm

private theorem mul_pow_bound {a bound shift limit : Nat} (small : a < 2 ^ bound)
    (bounded : shift ≤ limit) : a * 2 ^ shift < 2 ^ (bound + limit) := by
  calc
    _ ≤ a * 2 ^ limit := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bounded)
    _ < 2 ^ bound * 2 ^ limit := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
    _ = _ := (pow_add _ _ _).symm

private theorem register_power_bound {N : Std.Usize} (source : reference.Register N) :
    denote source < 2 ^ (64 * N.val) := by
  have bound := denote_bound source
  simpa only [radix, pow_mul] using bound

private theorem register_capacity {number bits width : Nat} (small : number < 2 ^ bits)
    (within : bits ≤ 64 * width) : number < radix ^ width := by
  apply small.trans_le
  simpa only [radix, pow_mul] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) within

theorem multiply_success {N : Std.Usize} (source : reference.Register N) (factor : Std.U64)
    (fits : denote source * factor.val < radix ^ N.val) :
    ∃ result, reference.Register.mul_word source factor = ok (result, 0#u64) ∧
      denote result = denote source * factor.val := by
  obtain ⟨⟨result, high⟩, called, arithmetic⟩ := spec_imp_exists (mul_word_spec source factor)
  dsimp only at arithmetic
  have zero : high.val = 0 := by
    have small : high.val * radix ^ N.val < 1 * radix ^ N.val := by omega
    have : high.val < 1 := (Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < radix))).mp small
    omega
  have same : high = 0#u64 := by scalar_tac
  refine ⟨result, by simpa only [same] using called, ?_⟩
  simpa only [zero, zero_mul, Nat.add_zero] using arithmetic

def rateNumerator (stock rate : binary64.Nonnegative) (displacement : reference.Register 34#usize) : Nat :=
  scaledMagnitude stock * scaledMagnitude rate * denote displacement * 2 ^ 1076

def capNumerator (stock : binary64.Nonnegative) : Nat := scaledMagnitude stock * 2 ^ 3224

def timingNumerator (stock right left : binary64.Nonnegative)
    (displacement : reference.Register 34#usize) : Nat :=
  min (capNumerator stock) (rateNumerator stock right displacement + rateNumerator stock left displacement)

theorem rate_charge_spec (stock rate : binary64.Nonnegative) (displacement : reference.Register 34#usize)
    (shift_capacity : stock.shift.val + rate.shift.val + 1076 ≤ Usize.max) :
    reference.history.release_time.rate_charge stock rate displacement ⦃ returned =>
      match returned with
      | .Ok result => denote result = rateNumerator stock rate displacement ∧
          rateNumerator stock rate displacement < radix ^ 132
      | .Err error => error = .Capacity .FieldAmount ∧
          radix ^ 132 ≤ rateNumerator stock rate displacement ⦄ := by
  have displacement_small : denote displacement < 2 ^ 2176 := register_power_bound displacement
  obtain ⟨expanded, expanded_call, expanded_value⟩ := place_success (TARGET := 36#usize)
    displacement 0#usize .FieldAmount (by decide) (by decide)
    (by simpa only [show (0#usize).val = 0 from rfl, show (36#usize).val = 36 from rfl, pow_zero, Nat.mul_one] using
      register_capacity (width := 36) displacement_small (by decide))
  have expanded_same : denote expanded = denote displacement := by
    simpa only [show (0#usize).val = 0 from rfl, pow_zero, Nat.mul_one] using expanded_value
  have stock_bound : stock.significand.val < 2 ^ 64 := stock.significand.hBounds
  have rate_bound : rate.significand.val < 2 ^ 64 := rate.significand.hBounds
  have stock_small : denote expanded * stock.significand.val < 2 ^ 2240 := by
    rw [expanded_same]
    exact mul_bound displacement_small stock_bound
  obtain ⟨with_stock, stock_call, stock_value⟩ := multiply_success expanded stock.significand
    (register_capacity stock_small (by decide))
  have stock_result_small : denote with_stock < 2 ^ 2240 := stock_value ▸ stock_small
  have product_small : denote with_stock * rate.significand.val < 2 ^ 2304 :=
    mul_bound stock_result_small rate_bound
  obtain ⟨product, product_call, product_value⟩ := multiply_success with_stock rate.significand
    (register_capacity product_small (by decide))
  obtain ⟨sum_shift, shift_call, shift_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := stock.shift) (y := rate.shift) (by scalar_tac))
  obtain ⟨shift, scale_call, scale_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := sum_shift) (y := 1076#usize) (by scalar_tac))
  have shift_count : shift.val = stock.shift.val + rate.shift.val + 1076 := by scalar_tac
  have numerator : denote product * 2 ^ shift.val = rateNumerator stock rate displacement := by
    rw [product_value, stock_value, expanded_same, shift_count]
    simp only [rateNumerator, scaledMagnitude, pow_add]
    ring
  obtain ⟨returned, place_call, arithmetic⟩ := spec_imp_exists
    (place_spec (TARGET := 132#usize) product shift .FieldAmount (by decide) (by decide))
  simp! only [reference.history.release_time.rate_charge, binary64.Nonnegative.parts,
    bind_tc_ok, expanded_call, core.result.Result.Insts.CoreOpsTry.branch, stock_call,
    product_call, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, shift_call, scale_call]
  rw [place_call]
  cases returned <;> simpa only [spec_ok, numerator, show (132#usize).val = 132 from rfl] using arithmetic

theorem rate_charge_refusal (stock rate : binary64.Nonnegative)
    (displacement : reference.Register 34#usize)
    (shift_capacity : stock.shift.val + rate.shift.val + 1076 ≤ Usize.max)
    (exhausted : radix ^ 132 ≤ rateNumerator stock rate displacement) :
    reference.history.release_time.rate_charge stock rate displacement = ok (.Err (.Capacity .FieldAmount)) := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists (rate_charge_spec stock rate displacement shift_capacity)
  cases returned with
  | Ok result => simp only at sound; omega
  | Err error => simpa only [sound.1] using called

theorem rate_numerator_bound (stock rate : binary64.Nonnegative)
    (displacement : reference.Register 34#usize) (stock_valid : MagnitudeValid stock)
    (rate_valid : MagnitudeValid rate) : rateNumerator stock rate displacement < 2 ^ 7448 := by
  have product_small : scaledMagnitude stock * scaledMagnitude rate * denote displacement < 2 ^ 6372 :=
    mul_bound (product_bound stock rate stock_valid rate_valid) (register_power_bound displacement)
  exact mul_pow_bound product_small (by decide : 1076 ≤ 1076)

theorem rate_charge_success (stock rate : binary64.Nonnegative)
    (displacement : reference.Register 34#usize) (stock_valid : MagnitudeValid stock)
    (rate_valid : MagnitudeValid rate) :
    ∃ result, reference.history.release_time.rate_charge stock rate displacement = ok (.Ok result) ∧
      denote result = rateNumerator stock rate displacement ∧ denote result < 2 ^ 7448 := by
  have small := rate_numerator_bound stock rate displacement stock_valid rate_valid
  obtain ⟨returned, called, sound⟩ := spec_imp_exists (rate_charge_spec stock rate displacement (by
    have := stock_valid.2
    have := rate_valid.2
    scalar_tac))
  cases returned with
  | Ok result => exact ⟨result, called, sound.1, sound.1 ▸ small⟩
  | Err error =>
    have fits : rateNumerator stock rate displacement < radix ^ 132 := register_capacity small (by decide)
    simp only at sound
    omega

theorem decoded_success (TARGET : Std.Usize) (stock : binary64.Nonnegative)
    (quantity : reference.history.HistoryQuantity) (target_width : TARGET.val ≤ 132)
    (fits : scaledMagnitude stock < radix ^ TARGET.val) :
    ∃ result, reference.history.decoded TARGET stock quantity = ok (.Ok result) ∧
      denote result = scaledMagnitude stock := by
  let source : reference.Register 1#usize := ⟨Array.make 1#usize [stock.significand]⟩
  have source_value : denote source = stock.significand.val := by
    simp [source, denote, value_succ, value_zero]
    rfl
  have source_fits : denote source * 2 ^ stock.shift.val < radix ^ TARGET.val := by
    simpa only [source_value, scaledMagnitude] using fits
  obtain ⟨result, called, arithmetic⟩ := place_success source stock.shift quantity (by decide) target_width source_fits
  refine ⟨result, ?_, ?_⟩
  · simp! only [reference.history.decoded, binary64.Nonnegative.parts, bind_tc_ok, from_limbs_spec]
    exact called
  · simpa only [source_value, scaledMagnitude] using arithmetic

theorem release_timing_success (stock : binary64.Nonnegative) (rates : Array binary64.Nonnegative 2#usize)
    (displacement : reference.Register 34#usize) (stock_valid : MagnitudeValid stock)
    (right_valid : MagnitudeValid rates.val[0]!) (left_valid : MagnitudeValid rates.val[1]!) :
    ∃ result, reference.history.release_time.AmountRadius.release_timing stock rates displacement = ok (.Ok result) ∧
      denote result = timingNumerator stock rates.val[0]! rates.val[1]! displacement := by
  obtain ⟨right, read_right, right_value⟩ := spec_imp_exists
    (Array.index_usize_spec rates 0#usize (by scalar_tac))
  obtain ⟨left, read_left, left_value⟩ := spec_imp_exists
    (Array.index_usize_spec rates 1#usize (by scalar_tac))
  have right_same : right = rates.val[0]! := by
    simpa only [show (0#usize).val = 0 from rfl, getElem!_pos rates.val 0 (by scalar_tac)] using right_value
  have left_same : left = rates.val[1]! := by
    simpa only [show (1#usize).val = 1 from rfl, getElem!_pos rates.val 1 (by scalar_tac)] using left_value
  obtain ⟨right_charge, right_call, right_arithmetic, right_small⟩ :=
    rate_charge_success stock right displacement stock_valid (right_same ▸ right_valid)
  obtain ⟨left_charge, left_call, left_arithmetic, left_small⟩ :=
    rate_charge_success stock left displacement stock_valid (left_same ▸ left_valid)
  have sum_small : denote right_charge + denote left_charge < 2 ^ 7449 := by
    calc
      _ < 2 ^ 7448 + 2 ^ 7448 := Nat.add_lt_add right_small left_small
      _ = _ := by rw [pow_succ]; omega
  obtain ⟨charge, sum_call, charge_arithmetic⟩ := checked_sum_success right_charge left_charge .FieldAmount
    (register_capacity sum_small (by decide))
  have decoded_fits : scaledMagnitude stock < radix ^ (33#usize).val :=
    register_capacity (magnitude_bound stock stock_valid) (by decide)
  obtain ⟨decoded, decoded_call, decoded_arithmetic⟩ := decoded_success 33#usize stock .FieldAmount
    (by decide) decoded_fits
  have cap_small : denote decoded * 2 ^ (3224#usize).val < 2 ^ 5322 := by
    rw [decoded_arithmetic]
    exact mul_pow_bound (limit := 3224) (magnitude_bound stock stock_valid) (by decide)
  obtain ⟨cap, cap_call, cap_arithmetic⟩ := place_success (TARGET := 132#usize) decoded 3224#usize .FieldAmount
    (by decide) (by decide) (register_capacity cap_small (by decide))
  have cap_value : denote cap = capNumerator stock := by
    simpa only [capNumerator, decoded_arithmetic, show (3224#usize).val = 3224 from rfl] using cap_arithmetic
  have charge_value : denote charge = rateNumerator stock right displacement + rateNumerator stock left displacement := by
    rw [charge_arithmetic, right_arithmetic, left_arithmetic]
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec charge cap)
  change Ordered (denote charge) (denote cap) order at ordered
  let result := if order = Ordering.gt then cap else charge
  have returned : reference.history.release_time.AmountRadius.release_timing stock rates displacement = ok (.Ok result) := by
    unfold reference.history.release_time.AmountRadius.release_timing
    simp! only [read_right, right_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      read_left, left_call, sum_call, decoded_call, cap_call, compared]
    cases order <;> rfl
  refine ⟨result, returned, ?_⟩
  rw [← right_same, ← left_same]
  unfold timingNumerator
  rw [← cap_value, ← charge_value]
  cases order <;> simp only [Ordered] at ordered
  · simpa only [result, reduceCtorEq, ↓reduceIte] using (min_eq_right ordered.le).symm
  · simpa only [result, reduceCtorEq, ↓reduceIte] using (min_eq_right ordered.le).symm
  · simpa only [result, ↓reduceIte] using (min_eq_left ordered.le).symm

theorem release_timing_spec (stock : binary64.Nonnegative) (rates : Array binary64.Nonnegative 2#usize)
    (displacement : reference.Register 34#usize) (stock_valid : MagnitudeValid stock)
    (right_valid : MagnitudeValid rates.val[0]!) (left_valid : MagnitudeValid rates.val[1]!) :
    reference.history.release_time.AmountRadius.release_timing stock rates displacement ⦃ returned =>
      ∃ result, returned = .Ok result ∧
        denote result = timingNumerator stock rates.val[0]! rates.val[1]! displacement ⦄ := by
  obtain ⟨result, called, arithmetic⟩ := release_timing_success stock rates displacement stock_valid right_valid left_valid
  rw [called]
  exact ⟨result, rfl, arithmetic⟩

theorem release_timing_first_rate_refusal (stock : binary64.Nonnegative) (rates : Array binary64.Nonnegative 2#usize)
    (displacement : reference.Register 34#usize) (right : binary64.Nonnegative)
    (read_right : Array.index_usize rates 0#usize = ok right)
    (shift_capacity : stock.shift.val + right.shift.val + 1076 ≤ Usize.max)
    (exhausted : radix ^ 132 ≤ rateNumerator stock right displacement) :
    reference.history.release_time.AmountRadius.release_timing stock rates displacement =
      ok (.Err (.Capacity .FieldAmount)) := by
  have refused := rate_charge_refusal stock right displacement shift_capacity exhausted
  simp! only [reference.history.release_time.AmountRadius.release_timing, read_right, refused,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
  rfl

def storedMagnitude (word : binary64.Nonnegative) : ℚ := (scaledMagnitude word : ℚ) / 2 ^ 1074

def elapsedDisplacement (displacement : reference.Register 34#usize) : ℚ := (denote displacement : ℚ) / 2 ^ 1074

theorem rate_lattice (stock rate : binary64.Nonnegative) (displacement : reference.Register 34#usize) :
    (rateNumerator stock rate displacement : ℚ) / 2 ^ 4297 =
      2 * storedMagnitude rate * storedMagnitude stock * elapsedDisplacement displacement := by
  have scale : (2 : ℚ) ^ 4297 = 2 ^ 1075 * (2 ^ 1074) ^ 3 := by
    rw [← pow_mul, ← pow_add]
  have double : (2 : ℚ) ^ 1076 = 2 ^ 1075 * 2 := pow_succ _ _
  simp only [rateNumerator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    storedMagnitude, elapsedDisplacement, scale, double]
  field_simp

theorem cap_lattice (stock : binary64.Nonnegative) :
    (capNumerator stock : ℚ) / 2 ^ 4297 = 2 * storedMagnitude stock := by
  have scale : (2 : ℚ) ^ 4297 = 2 ^ 3224 * 2 ^ 1073 := by rw [← pow_add]
  have double : (2 : ℚ) ^ 1074 = 2 ^ 1073 * 2 := pow_succ _ _
  simp only [capNumerator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, storedMagnitude, scale, double]
  field_simp

theorem timing_lattice (stock right left : binary64.Nonnegative) (displacement : reference.Register 34#usize) :
    (timingNumerator stock right left displacement : ℚ) / 2 ^ 4297 =
      min (2 * storedMagnitude stock)
        (2 * (storedMagnitude right + storedMagnitude left) * storedMagnitude stock * elapsedDisplacement displacement) := by
  unfold timingNumerator
  rw [Nat.cast_min, Nat.cast_add, ← min_div_div_right (by positivity), add_div,
    cap_lattice, rate_lattice, rate_lattice]
  congr 1
  ring

theorem release_timing_exact_charge (stock : binary64.Nonnegative) (rates : Array binary64.Nonnegative 2#usize)
    (displacement : reference.Register 34#usize) (stock_valid : MagnitudeValid stock)
    (right_valid : MagnitudeValid rates.val[0]!) (left_valid : MagnitudeValid rates.val[1]!) :
    ∃ result, reference.history.release_time.AmountRadius.release_timing stock rates displacement = ok (.Ok result) ∧
      (denote result : ℚ) / 2 ^ 4297 = min (2 * storedMagnitude stock)
        (2 * (storedMagnitude rates.val[0]! + storedMagnitude rates.val[1]!) *
          storedMagnitude stock * elapsedDisplacement displacement) := by
  obtain ⟨result, called, arithmetic⟩ := release_timing_success stock rates displacement stock_valid right_valid left_valid
  refine ⟨result, called, ?_⟩
  rw [arithmetic]
  exact timing_lattice stock rates.val[0]! rates.val[1]! displacement

end Navier.SourceProofs.Arithmetic.ReleaseTiming

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.at_or_after_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.at_or_after_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.maximum_displacement_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.maximum_displacement_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.maximum_displacement_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.maximum_displacement_inside

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.maximum_displacement_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.maximum_displacement_outside

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.place_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.place_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.place_loop1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.place_loop1_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.place_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.place_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.place_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.place_success

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.place_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.place_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.multiply_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.multiply_success

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.rateNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.rateNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.capNumerator' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.capNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.timingNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.timingNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_charge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_charge_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_charge_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_charge_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_numerator_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_numerator_bound

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_charge_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_charge_success

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.decoded_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.decoded_success

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_success

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_first_rate_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_first_rate_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.storedMagnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.storedMagnitude

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.elapsedDisplacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.elapsedDisplacement

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.rate_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.cap_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.cap_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.timing_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.timing_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_exact_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTiming.release_timing_exact_charge
