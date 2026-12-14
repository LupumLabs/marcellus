import Navier.UnitSignCapture.Word.Limbs

/-! The schoolbook product of magnitudes into 70 limbs, ported from
`Navier.Stokes3ViscosityProducerCapture.LimbProduct`. The row loop keeps its carry below the
radix and the limbs from `row + length` on untouched; the outer loop keeps the full value
`value left row * mag right`. The 70 limbs never overflow, so the product refuses exactly when
some limb from 35 on is nonzero. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture

set_option autoImplicit false

/-- The value of all 70 limbs of a product. -/
def wideValue (a : WideLimbs) : ℕ := value a.val 70

/-- Zero limbs from `start` on. -/
def ZeroFrom {N : Usize} (a : Array U64 N) (start : ℕ) : Prop :=
  ∀ i, start ≤ i → a.val[i]! = 0#u64

theorem zeroFrom_mono {N : Usize} {a : Array U64 N} {m n : ℕ} (zero : ZeroFrom a m)
    (order : m ≤ n) : ZeroFrom a n :=
  fun i hi => zero i (order.trans hi)

theorem zeroFrom_set {N : Usize} {a : Array U64 N} {start : ℕ} (zero : ZeroFrom a start)
    (i : Usize) (x : U64) (below : i.val < start) : ZeroFrom (a.set i x) start := by
  intro j hj
  rw [Array.set_val_eq]
  by_cases inside : j < a.val.length
  · rw [getElem!_pos _ j (by simpa using inside), List.getElem_set_ne (by omega)
      (by simpa using inside), ← getElem!_pos a.val j inside]
    exact zero j hj
  · rw [getElem!_neg _ j (by simpa using inside)]
    rfl

theorem zeroFrom_repeat (N : Usize) (start : ℕ) : ZeroFrom (Array.repeat N 0#u64) start :=
  fun i _ => limbs_repeat N i

theorem wide_value_of_zero {a : WideLimbs} {start : ℕ} (zero : ZeroFrom a start)
    (bounded : start ≤ 70) : wideValue a = value a.val start :=
  value_of_zero_above a.val bounded fun i h1 _ => zero i h1

theorem limbs_value_of_zero {a : Limbs} {start : ℕ} (zero : ∀ i, start ≤ i → i < 35 →
    a.val[i]! = 0#u64) (bounded : start ≤ 35) : mag a = value a.val start :=
  value_of_zero_above a.val bounded zero

theorem cast_u128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_trans (digit_lt x) (by norm_num))

private theorem usize_room : 140 ≤ Usize.max :=
  (show (140 : ℕ) ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1

/-- One column of a row. -/
private theorem row_step (digit : U64) (right : Limbs) (length row column : Usize)
    (wide : WideLimbs) (carry : U128) (rowIn : row.val < 35) (lengthIn : length.val ≤ 35)
    (active : column.val < length.val) (carryIn : carry.val < radix)
    (zero : ZeroFrom wide (row.val + length.val)) :
    ∃ (next : WideLimbs) (nextCarry : U128) (nextColumn : Usize),
      kernel.mul_row_loop.body digit right length row wide carry column =
        ok (cont (next, nextCarry, nextColumn)) ∧
      nextColumn.val = column.val + 1 ∧ nextCarry.val < radix ∧
      ZeroFrom next (row.val + length.val) ∧
      wideValue next + nextCarry.val * radix ^ (row.val + column.val + 1) =
        wideValue wide + carry.val * radix ^ (row.val + column.val) +
          digit.val * right.val[column.val]!.val * radix ^ (row.val + column.val) := by
  have columnIn : column.val < 35 := by omega
  obtain ⟨slot, slotCall, slotVal⟩ := spec_imp_exists
    (Usize.add_spec (x := row) (y := column) (by have := usize_room; omega))
  have slotIs : slot.val = row.val + column.val := by scalar_tac
  have slotIn : slot.val < 70 := by omega
  have xSmall := digit_lt digit
  have ySmall := digit_lt right.val[column.val]!
  have oldSmall := digit_lt wide.val[slot.val]!
  have maxValue : U128.max = (radix - 1) * (radix - 1) + (radix - 1) + (radix - 1) := by
    norm_num [radix, U128.max, U128.numBits]
  have productBound : digit.val * right.val[column.val]!.val ≤ (radix - 1) * (radix - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨product, productCall, productVal⟩ := spec_imp_exists
    (U128.mul_spec (x := UScalar.cast .U128 digit)
      (y := UScalar.cast .U128 right.val[column.val]!)
      (by rw [cast_u128, cast_u128, maxValue]; omega))
  obtain ⟨subtotal, subtotalCall, subtotalVal⟩ := spec_imp_exists
    (U128.add_spec (x := product) (y := UScalar.cast .U128 wide.val[slot.val]!)
      (by rw [productVal, cast_u128, cast_u128, cast_u128, maxValue]; omega))
  obtain ⟨total, totalCall, totalVal⟩ := spec_imp_exists
    (U128.add_spec (x := subtotal) (y := carry)
      (by rw [subtotalVal, productVal, cast_u128, cast_u128, cast_u128, maxValue]; omega))
  have totalIs : total.val = digit.val * right.val[column.val]!.val + wide.val[slot.val]!.val +
      carry.val := by
    rw [totalVal, subtotalVal, productVal, cast_u128, cast_u128, cast_u128]
  let low := UScalar.cast .U64 total
  have lowVal : low.val = total.val % radix := UScalar.cast_val_eq .U64 total
  obtain ⟨nextCarry, carryCall, carryVal, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec total 64#i32 (by decide) (by decide))
  have carryValue : nextCarry.val = total.val / radix := by
    change nextCarry.val = total.val >>> 64 at carryVal
    simpa only [Nat.shiftRight_eq_div_pow] using carryVal
  have nextCarryIn : nextCarry.val < radix := by
    rw [carryValue]
    apply (Nat.div_lt_iff_lt_mul (by norm_num [radix] : 0 < radix)).2
    have small := total.hmax
    change total.val < 2 ^ 128 at small
    norm_num [radix] at small ⊢
    exact small
  obtain ⟨nextColumn, nextCall, nextVal⟩ := spec_imp_exists
    (Usize.add_spec (x := column) (y := 1#usize) (by have := usize_room; scalar_tac))
  refine ⟨wide.set slot low, nextCarry, nextColumn, ?_, by scalar_tac, nextCarryIn, ?_, ?_⟩
  · simp only [kernel.mul_row_loop.body, if_pos (show column < length by scalar_tac), slotCall,
      read_limb right column columnIn, read_limb wide slot slotIn, lift, bind_tc_ok]
    simp only [productCall, subtotalCall, totalCall, write_limb wide slot low slotIn, carryCall,
      nextCall, bind_tc_ok, low]
  · exact zeroFrom_set zero slot low (by omega)
  · have balance := value_set_balance wide.val slot.val 70 low slotIn
      (by rw [wide.length_eq]; rfl)
    have splitDigit : low.val + nextCarry.val * radix =
        digit.val * right.val[column.val]!.val + wide.val[slot.val]!.val + carry.val := by
      rw [lowVal, carryValue, Nat.mul_comm (total.val / radix) radix, Nat.mod_add_div, totalIs]
    have weighted : (low.val + nextCarry.val * radix) * radix ^ (row.val + column.val) =
        (digit.val * right.val[column.val]!.val + wide.val[slot.val]!.val + carry.val) *
          radix ^ (row.val + column.val) := by rw [splitDigit]
    unfold wideValue
    rw [Array.set_val_eq, pow_succ, slotIs]
    rw [slotIs] at balance weighted
    zify at balance weighted ⊢
    linear_combination balance + weighted

/-- The row loop conserves the full value and its carried digit. -/
theorem row_returns (digit : U64) (right : Limbs) (length row : Usize) (wide : WideLimbs)
    (carry : U128) (column : Usize) (rowIn : row.val < 35) (lengthIn : length.val ≤ 35)
    (columnIn : column.val ≤ length.val) (carryIn : carry.val < radix)
    (zero : ZeroFrom wide (row.val + length.val)) :
    ∃ (out : WideLimbs) (outCarry : U128),
      kernel.mul_row_loop wide digit right length row carry column = ok (out, outCarry) ∧
      outCarry.val < radix ∧ ZeroFrom out (row.val + length.val) ∧
      wideValue out + outCarry.val * radix ^ (row.val + length.val) +
          digit.val * value right.val column.val * radix ^ row.val =
        wideValue wide + carry.val * radix ^ (row.val + column.val) +
          digit.val * value right.val length.val * radix ^ row.val := by
  have byRank (rank : ℕ) : ∀ (wide : WideLimbs) (carry : U128) (column : Usize),
      column.val ≤ length.val → carry.val < radix → ZeroFrom wide (row.val + length.val) →
      length.val - column.val = rank →
      ∃ (out : WideLimbs) (outCarry : U128),
        kernel.mul_row_loop wide digit right length row carry column = ok (out, outCarry) ∧
        outCarry.val < radix ∧ ZeroFrom out (row.val + length.val) ∧
        wideValue out + outCarry.val * radix ^ (row.val + length.val) +
            digit.val * value right.val column.val * radix ^ row.val =
          wideValue wide + carry.val * radix ^ (row.val + column.val) +
            digit.val * value right.val length.val * radix ^ row.val := by
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
      intro wide carry column columnIn carryIn zero rankEq
      by_cases active : column.val < length.val
      · obtain ⟨next, nextCarry, nextColumn, stepCall, nextVal, carryBound, nextZero,
          stepValue⟩ := row_step digit right length row column wide carry rowIn lengthIn
            active carryIn zero
        obtain ⟨out, outCarry, outCall, outBound, outZero, outValue⟩ :=
          ih (length.val - nextColumn.val) (by omega) next nextCarry nextColumn
            (by omega) carryBound nextZero rfl
        refine ⟨out, outCarry, ?_, outBound, outZero, ?_⟩
        · rw [kernel.mul_row_loop, loop.eq_def]
          simp only [stepCall]
          exact outCall
        · rw [nextVal, value_succ] at outValue
          simp only [pow_add, pow_succ] at stepValue outValue ⊢
          ring_nf at stepValue outValue ⊢
          omega
      · have atEnd : column.val = length.val := by omega
        refine ⟨wide, carry, ?_, carryIn, zero, ?_⟩
        · rw [kernel.mul_row_loop, loop.eq_def]
          simp only [kernel.mul_row_loop.body, if_neg (show ¬ column < length by scalar_tac)]
        · rw [atEnd]
  exact byRank _ wide carry column columnIn carryIn zero rfl

/-- One row: `wide + digit · value right length · 2^(64 row)`, the zero limbs moving up by one. -/
theorem mul_row_spec (wide : WideLimbs) (digit : U64) (right : Limbs) (length row : Usize)
    (rowIn : row.val < 35) (lengthIn : length.val ≤ 35)
    (zero : ZeroFrom wide (row.val + length.val)) :
    ∃ out : WideLimbs, kernel.mul_row wide digit right length row = ok out ∧
      ZeroFrom out (row.val + length.val + 1) ∧
      wideValue out = wideValue wide +
        digit.val * value right.val length.val * radix ^ row.val := by
  obtain ⟨middle, carry, rowCall, carryBound, middleZero, rowValue⟩ :=
    row_returns digit right length row wide 0#u128 0#usize rowIn lengthIn
      (by simp) (by simp [radix]) zero
  have rowMeaning : wideValue middle + carry.val * radix ^ (row.val + length.val) =
      wideValue wide + digit.val * value right.val length.val * radix ^ row.val := by
    simpa only [show (0#usize : Usize).val = 0 from rfl, show (0#u128 : U128).val = 0 from rfl,
      value_zero, mul_zero, zero_mul, add_zero] using rowValue
  obtain ⟨slot, slotCall, slotVal⟩ := spec_imp_exists
    (Usize.add_spec (x := row) (y := length) (by have := usize_room; omega))
  have slotIs : slot.val = row.val + length.val := by scalar_tac
  have slotIn : slot.val < 70 := by omega
  let low := UScalar.cast .U64 carry
  have lowVal : low.val = carry.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt carryBound
  refine ⟨middle.set slot low, ?_, ?_, ?_⟩
  · simp only [kernel.mul_row, rowCall, slotCall, lift, bind_tc_ok]
    exact write_limb middle slot low slotIn
  · exact zeroFrom_set (zeroFrom_mono middleZero (Nat.le_succ _)) slot low (by omega)
  · have empty : middle.val[slot.val]! = 0#u64 := middleZero slot.val (by omega)
    have written := value_set_balance middle.val slot.val 70 low slotIn
      (by rw [middle.length_eq]; rfl)
    rw [empty, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero, lowVal, slotIs]
      at written
    unfold wideValue at rowMeaning ⊢
    rw [Array.set_val_eq, slotIs, written, rowMeaning]

theorem product_limbs_N : kernel.PRODUCT_LIMBS = ok 70#usize := by
  unfold kernel.PRODUCT_LIMBS
  rw [limbs_N]
  obtain ⟨v, call, value⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := 35#usize) (by scalar_tac))
  have same : v = 70#usize := UScalar.eq_of_val_eq (by scalar_tac)
  rw [call, same]

/-- The row loop builds `value left row * value right length`. -/
theorem rows_returns (left right : Limbs) (la lb : Usize) (wide : WideLimbs) (row : Usize)
    (laIn : la.val ≤ 35) (lbIn : lb.val ≤ 35) (rowIn : row.val ≤ la.val)
    (zero : ZeroFrom wide (row.val + lb.val))
    (meaning : wideValue wide = value left.val row.val * value right.val lb.val) :
    ∃ out : WideLimbs, kernel.magnitude_mul_loop left right la lb wide row = ok out ∧
      wideValue out = value left.val la.val * value right.val lb.val := by
  have byRank (rank : ℕ) : ∀ (wide : WideLimbs) (row : Usize), row.val ≤ la.val →
      ZeroFrom wide (row.val + lb.val) →
      wideValue wide = value left.val row.val * value right.val lb.val →
      la.val - row.val = rank →
      ∃ out : WideLimbs, kernel.magnitude_mul_loop left right la lb wide row = ok out ∧
        wideValue out = value left.val la.val * value right.val lb.val := by
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
      intro wide row rowIn zero meaning rankEq
      by_cases active : row.val < la.val
      · have rowLimb : row.val < 35 := by omega
        obtain ⟨next, nextCall, nextZero, nextValue⟩ :=
          mul_row_spec wide left.val[row.val]! right lb row rowLimb lbIn zero
        obtain ⟨nextRow, rowCall, _⟩ := spec_imp_exists
          (Usize.add_spec (x := row) (y := 1#usize) (by have := usize_room; scalar_tac))
        have nextRowIs : nextRow.val = row.val + 1 := by scalar_tac
        obtain ⟨out, outCall, outValue⟩ := ih (la.val - nextRow.val) (by omega) next nextRow
          (by omega) (by rw [nextRowIs]; exact zeroFrom_mono nextZero (by omega))
          (by rw [nextValue, meaning, nextRowIs, value_succ]; ring) rfl
        refine ⟨out, ?_, outValue⟩
        rw [kernel.magnitude_mul_loop, loop.eq_def]
        simp only [kernel.magnitude_mul_loop.body, if_pos (show row < la by scalar_tac),
          read_limb left row rowLimb, nextCall, rowCall, bind_tc_ok]
        exact outCall
      · have atEnd : row.val = la.val := by omega
        refine ⟨wide, ?_, by rw [← atEnd]; exact meaning⟩
        rw [kernel.magnitude_mul_loop, loop.eq_def]
        simp only [kernel.magnitude_mul_loop.body, if_neg (show ¬ row < la by scalar_tac)]
  exact byRank _ wide row rowIn zero meaning rfl

/-- `high_zero` decides whether the product fits 35 limbs. -/
theorem high_zero_spec (wide : WideLimbs) :
    kernel.high_zero wide ⦃ r => (r = true ↔ wideValue wide < radix ^ 35) ⦄ := by
  unfold kernel.high_zero kernel.high_zero_loop
  rw [limbs_N]
  apply loop.spec_decr_nat
    (measure := fun index : Usize => 70 - index.val)
    (inv := fun index : Usize => 35 ≤ index.val ∧ index.val ≤ 70 ∧
      ∀ i, 35 ≤ i → i < index.val → wide.val[i]! = 0#u64)
  · rintro index ⟨low, bounded, zero⟩
    simp only [kernel.high_zero_loop.body, product_limbs_N, bind_tc_ok]
    by_cases running : index < 70#usize
    · rw [if_pos running]
      have inside : index.val < 70 := by scalar_tac
      simp only [read_limb wide index inside, bind_tc_ok]
      by_cases nonzero : wide.val[index.val]! != 0#u64
      · simp only [nonzero, if_true, spec_ok]
        have digit : 0 < wide.val[index.val]!.val := by
          have ne := bne_iff_ne.mp nonzero
          by_contra h
          exact ne (UScalar.eq_of_val_eq (by simp at h ⊢; omega))
        constructor
        · intro h; cases h
        · intro small
          have top : value wide.val (index.val + 1) ≤ wideValue wide :=
            prefix_mono wide.val (show index.val + 1 ≤ 70 by omega)
          rw [value_succ] at top
          have power : radix ^ 35 ≤ radix ^ index.val :=
            Nat.pow_le_pow_right (by norm_num) low
          nlinarith
      · obtain ⟨next, nextCall, _⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have nextIs : next.val = index.val + 1 := by scalar_tac
        simp only [nonzero, Bool.false_eq_true, if_false, nextCall, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro i h1 h2
        rcases Nat.lt_or_ge i index.val with lt | ge
        · exact zero i h1 lt
        · rw [show i = index.val by omega]
          exact not_not.mp (mt bne_iff_ne.mpr nonzero)
    · rw [if_neg running]
      simp only [spec_ok, true_iff]
      have finished : index.val = 70 := by scalar_tac
      unfold wideValue
      rw [value_of_zero_above wide.val (show 35 ≤ 70 by norm_num)
        (fun i h1 h2 => zero i h1 (by omega))]
      exact prefix_bound wide.val 35
  · refine ⟨by simp, by simp, fun i h1 h2 => absurd h2 (by simp; omega)⟩

/-- `low_half` copies the limbs below 35. -/
theorem low_half_spec (wide : WideLimbs) :
    kernel.low_half wide ⦃ low => mag low = value wide.val 35 ⦄ := by
  unfold kernel.low_half kernel.low_half_loop
  apply loop.spec_decr_nat
    (measure := fun state : Limbs × Usize => 35 - state.2.val)
    (inv := fun state : Limbs × Usize => state.2.val ≤ 35 ∧
      value state.1.val state.2.val = value wide.val state.2.val ∧
      ∀ i, state.2.val ≤ i → state.1.val[i]! = 0#u64)
  · rintro ⟨low, index⟩ ⟨bounded, copied, zero⟩
    dsimp only at bounded copied zero
    simp only [kernel.low_half_loop.body, limbs_N]
    by_cases running : index < 35#usize
    · rw [if_pos running]
      have inside : index.val < 35 := by scalar_tac
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = index.val + 1 := by scalar_tac
      simp only [read_limb wide index (by simp; omega), write_limb low index _ inside, nextCall,
        bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [nextIs, Array.set_val_eq, value_set_next low.val index.val _
          (by rw [low.length_eq]; exact inside), copied, value_succ]
      · intro i hi
        have := zeroFrom_set (a := low) (start := index.val + 1)
          (fun j hj => zero j (by omega)) index wide.val[index.val]! (by omega)
        exact this i (by omega)
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : index.val = 35 := by scalar_tac
      rw [finished] at copied
      exact copied
  · refine ⟨by simp, by simp [value_zero], fun i _ => limbs_repeat 35#usize i⟩

/-- `magnitude_mul` returns the product below `2^2240`, and `none` exactly at and above it. -/
theorem magnitude_mul_spec (a b : Limbs) :
    kernel.magnitude_mul a b ⦃ o => match o with
      | none => radix ^ 35 ≤ mag a * mag b
      | some p => mag p = mag a * mag b ⦄ := by
  unfold kernel.magnitude_mul
  obtain ⟨la, laCall, laMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨lb, lbCall, lbMeaning⟩ := spec_imp_exists (length_spec b)
  obtain ⟨wide, wideCall, productValue⟩ := rows_returns a b la lb (Array.repeat 70#usize 0#u64)
    0#usize laMeaning.1 lbMeaning.1 (by simp) (zeroFrom_repeat _ _)
    (by rw [wideValue, value_repeat, show (0#usize : Usize).val = 0 from rfl, value_zero,
      zero_mul])
  rw [length_value laMeaning, length_value lbMeaning] at productValue
  simp only [laCall, lbCall, wideCall, bind_tc_ok]
  obtain ⟨fits, fitsCall, fitsMeaning⟩ := spec_imp_exists (high_zero_spec wide)
  rw [fitsCall, bind_tc_ok]
  cases fits with
  | true =>
    have small := fitsMeaning.mp rfl
    simp only [↓reduceIte]
    apply spec_bind (low_half_spec wide)
    intro low lowValue
    simp only [spec_ok]
    rw [lowValue, ← productValue]
    exact (value_of_zero_above wide.val (show 35 ≤ 70 by norm_num) (fun i h1 h2 => by
      by_contra nonzero
      have digit : 0 < wide.val[i]!.val := by
        by_contra h
        exact nonzero (UScalar.eq_of_val_eq (by simp at h ⊢; omega))
      have top : value wide.val (i + 1) ≤ wideValue wide :=
        prefix_mono wide.val (show i + 1 ≤ 70 by omega)
      rw [value_succ] at top
      have power : radix ^ 35 ≤ radix ^ i := Nat.pow_le_pow_right (by norm_num) h1
      nlinarith)).symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have big : ¬ wideValue wide < radix ^ 35 := fun h => absurd (fitsMeaning.mpr h) (by simp)
    omega

end Navier.UnitSignCapture
