import Max.Generated.SixthMomentSource
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact arithmetic and verdicts for the captured sixth-moment cube checker. -/

namespace Max.SixthMomentNative

open Aeneas Aeneas.Std Result WP MaxSixthMomentSource

set_option autoImplicit false

private def ShiftedOrder (lhs rhs : ℕ) (difference : ℤ) : Prop :=
  lhs * 2 ^ difference.toNat ≤ rhs * 2 ^ (-difference).toNat

private instance (lhs rhs : ℕ) (difference : ℤ) : Decidable (ShiftedOrder lhs rhs difference) := by
  unfold ShiftedOrder
  infer_instance

private theorem order_positive_shift (lhs rhs : ℕ) {difference : ℤ} (nonneg : 0 ≤ difference) :
    ShiftedOrder lhs rhs difference ↔ lhs ≤ rhs / 2 ^ difference.toNat := by
  unfold ShiftedOrder
  rw [Int.toNat_of_nonpos (show -difference ≤ 0 by omega), pow_zero, Nat.mul_one]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).symm

private theorem order_negative_shift {lhs : ℕ} (rhs : ℕ) {difference : ℤ}
    (positive : 0 < lhs) (nonpos : difference ≤ 0) :
    ShiftedOrder lhs rhs difference ↔ (lhs - 1) / 2 ^ (-difference).toNat < rhs := by
  unfold ShiftedOrder
  rw [Int.toNat_of_nonpos nonpos, pow_zero, Nat.mul_one,
    Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
  omega

private theorem below_wide_shift (word : U128) {shift : ℤ} (large : 128 ≤ shift) :
    word.val < 2 ^ shift.toNat := by
  have wordBound : word.val < 2 ^ 128 := U128.lt_succ_max word
  exact wordBound.trans_le (Nat.pow_le_pow_right (by decide) (show 128 ≤ shift.toNat by omega))

private theorem shift_cast (word : I16) (nonneg : 0 ≤ word.val) (small : word.val < 128) :
    ∃ shift : U32, lift (IScalar.hcast .U32 word) = ok shift ∧ shift.val = word.val.toNat := by
  have fits : 0 ≤ word.val ∧ word.val ≤ UScalar.max .U32 := by
    refine ⟨nonneg, ?_⟩
    simp only [UScalar.max_UScalarTy_U32_eq, U32.max_eq, Nat.cast_ofNat]
    omega
  obtain ⟨shift, run, val⟩ := spec_imp_exists (IScalar.hcast_inBounds_spec .U32 word fits)
  exact ⟨shift, run, by omega⟩

private theorem shifted_le_execution (lhs rhs : U128) (difference : I16) :
    shifted_le lhs rhs difference = ok (decide (ShiftedOrder lhs.val rhs.val difference.val)) := by
  by_cases lhsZero : lhs = 0#u128
  · simp [shifted_le, lhsZero, ShiftedOrder]
  have lhsPos : 0 < lhs.val := Nat.pos_of_ne_zero (fun h => lhsZero (UScalar.eq_of_val_eq h))
  by_cases rhsZero : rhs = 0#u128
  · have impossible : ¬ ShiftedOrder lhs.val 0 difference.val := by
      have positive : 0 < lhs.val * 2 ^ difference.val.toNat := Nat.mul_pos lhsPos (Nat.pow_pos (by decide))
      simpa [ShiftedOrder] using Nat.not_le_of_gt positive
    simp [shifted_le, lhsZero, rhsZero, impossible]
  have rhsPos : 0 < rhs.val := Nat.pos_of_ne_zero (fun h => rhsZero (UScalar.eq_of_val_eq h))
  rw [shifted_le, if_neg lhsZero, if_neg rhsZero]
  by_cases high : 128 ≤ difference.val
  · have cond : (128#i16 : I16) ≤ difference := (IScalar.le_equiv _ _).mpr high
    have impossible : ¬ ShiftedOrder lhs.val rhs.val difference.val := by
      rw [order_positive_shift _ _ (by omega), Nat.div_eq_of_lt (below_wide_shift rhs high)]
      exact Nat.not_le_of_gt lhsPos
    simp [cond, impossible]
  have belowHigh : ¬ (128#i16 : I16) ≤ difference := fun h => high ((IScalar.le_equiv _ _).mp h)
  rw [if_neg belowHigh]
  by_cases low : difference.val ≤ -128
  · have cond : difference ≤ (-128)#i16 := (IScalar.le_equiv _ _).mpr low
    have valid : ShiftedOrder lhs.val rhs.val difference.val := by
      rw [order_negative_shift rhs.val lhsPos (by omega),
        Nat.div_eq_of_lt ((Nat.sub_le _ _).trans_lt (below_wide_shift lhs (by omega)))]
      exact rhsPos
    simp [cond, valid]
  have aboveLow : ¬ difference ≤ (-128)#i16 := fun h => low ((IScalar.le_equiv _ _).mp h)
  rw [if_neg aboveLow]
  by_cases nonneg : 0 ≤ difference.val
  · have cond : (0#i16 : I16) ≤ difference := (IScalar.le_equiv _ _).mpr nonneg
    obtain ⟨shift, castRun, castVal⟩ := shift_cast difference nonneg (by omega)
    obtain ⟨out, shiftRun, shiftVal, _⟩ :=
      spec_imp_exists (U128.ShiftRight_spec rhs shift (by omega))
    simp [cond, castRun, shiftRun, UScalar.le_equiv, shiftVal, castVal, Nat.shiftRight_eq_div_pow,
      order_positive_shift lhs.val rhs.val nonneg]
  · have cond : ¬ (0#i16 : I16) ≤ difference := fun h => nonneg ((IScalar.le_equiv _ _).mp h)
    have negSafe : difference.val ≠ IScalar.min .I16 := by
      rw [IScalar.min_IScalarTy_I16_eq, I16.min_eq]
      omega
    obtain ⟨previous, subRun, subVal, _⟩ := spec_imp_exists (U128.sub_spec (x := lhs)
      (y := 1#u128) (by change 1 ≤ lhs.val; omega))
    obtain ⟨negated, negRun, negVal⟩ := spec_imp_exists (HNeg.hNeg.step difference negSafe)
    obtain ⟨shift, castRun, castVal⟩ := shift_cast negated (by omega) (by omega)
    obtain ⟨out, shiftRun, shiftVal, _⟩ :=
      spec_imp_exists (U128.ShiftRight_spec previous shift (by omega))
    have nonpos : difference.val ≤ 0 := by omega
    simp [cond, subRun, negRun, castRun, shiftRun, UScalar.lt_equiv, shiftVal, castVal, negVal,
      subVal, Nat.shiftRight_eq_div_pow, order_negative_shift rhs.val lhsPos nonpos]

@[local step] private theorem widen_u16 (word : U16) :
    lift (UScalar.cast .U128 word) ⦃ wide => wide.val = word.val ⦄ :=
  UScalar.cast_inBounds_spec .U128 word (by scalar_tac)

@[local step] private theorem times_square_spec (coefficient base : U16) :
    times_square coefficient base ⦃ out =>
      out.val = coefficient.val * base.val ^ 2 ∧ out.val ≤ 2 ^ 48 ⦄ := by
  have coefficientBound : coefficient.val ≤ 2 ^ 16 := (U16.lt_succ_max coefficient).le
  have baseBound : base.val ≤ 2 ^ 16 := (U16.lt_succ_max base).le
  unfold times_square
  step as ⟨wideBase, baseValue⟩
  step as ⟨wideCoefficient, coefficientValue⟩
  have partialBound : wideCoefficient.val * wideBase.val ≤ 2 ^ 32 := by
    rw [baseValue, coefficientValue]
    exact (Nat.mul_le_mul coefficientBound baseBound).trans (by decide)
  have partialFits : wideCoefficient.val * wideBase.val ≤ U128.max :=
    partialBound.trans (by rw [U128.max_eq]; decide)
  step as ⟨intermediate, intermediateValue⟩
  have intermediateBound : intermediate.val ≤ 2 ^ 32 := intermediateValue.symm ▸ partialBound
  have resultBound : intermediate.val * wideBase.val ≤ 2 ^ 48 := by
    rw [baseValue]
    exact (Nat.mul_le_mul intermediateBound baseBound).trans (by decide)
  have resultFits : intermediate.val * wideBase.val ≤ U128.max :=
    resultBound.trans (by rw [U128.max_eq]; decide)
  step as ⟨out, outValue⟩
  exact ⟨by rw [outValue, intermediateValue, coefficientValue, baseValue, pow_two, Nat.mul_assoc],
    outValue.symm ▸ resultBound⟩

@[local step] private theorem widen_i8 (word : I8) :
    lift (IScalar.cast .I16 word) ⦃ wide => wide.val = word.val ⦄ := by
  simpa only [lift, WP.spec_ok] using IScalar.val_mod_pow_greater_numBits .I16 word (by decide)

private theorem exponent_bounds (word : I8) : -128 ≤ word.val ∧ word.val ≤ 127 := by
  have h := word.hBounds
  simp only [IScalarTy.I8_numBits_eq] at h
  omega

/-- The denominators of all three supplied bounds are positive. -/
def ValidRatios (moment volume alpha : Ratio) : Prop :=
  0 < moment.denominator.val ∧ 0 < volume.denominator.val ∧ 0 < alpha.denominator.val

private def leftCross (moment volume alpha : Ratio) : ℕ :=
  (moment.numerator.val * volume.numerator.val ^ 2) * alpha.denominator.val ^ 3

private def rightCross (moment volume alpha : Ratio) : ℕ :=
  alpha.numerator.val ^ 3 * (moment.denominator.val * volume.denominator.val ^ 2)

private def exponentDifference (moment volume alpha : Ratio) : ℤ :=
  moment.exponent.val + 2 * volume.exponent.val - 3 * alpha.exponent.val

private theorem cross_product_fits {left right : U128} (leftFits : left.val ≤ 2 ^ 48)
    (rightFits : right.val ≤ 2 ^ 48) : left.val * right.val ≤ U128.max :=
  (Nat.mul_le_mul leftFits rightFits).trans (by rw [U128.max_eq]; decide)

private theorem check_valid_spec (moment volume alpha : Ratio) (valid : ValidRatios moment volume alpha) :
    check_cube moment volume alpha ⦃ verdict => verdict =
      if ShiftedOrder (leftCross moment volume alpha) (rightCross moment volume alpha)
        (exponentDifference moment volume alpha) then .Certified else .Insufficient ⦄ := by
  classical
  have momentDen : moment.denominator ≠ 0#u16 := fun h => (Nat.ne_of_gt valid.1) (UScalar.val_eq_of_eq h)
  have volumeDen : volume.denominator ≠ 0#u16 := fun h => (Nat.ne_of_gt valid.2.1) (UScalar.val_eq_of_eq h)
  have alphaDen : alpha.denominator ≠ 0#u16 := fun h => (Nat.ne_of_gt valid.2.2) (UScalar.val_eq_of_eq h)
  have momentRange := exponent_bounds moment.exponent
  have volumeRange := exponent_bounds volume.exponent
  have alphaRange := exponent_bounds alpha.exponent
  simp only [check_cube, momentDen, volumeDen, alphaDen, if_false]
  step as ⟨leftNumerators, leftNumVal, leftNumFits⟩
  step as ⟨leftDenominators, leftDenVal, leftDenFits⟩
  have leftFits := cross_product_fits leftNumFits leftDenFits
  step as ⟨lhs, lhsValue⟩
  step as ⟨rightNumerators, rightNumVal, rightNumFits⟩
  step as ⟨rightDenominators, rightDenVal, rightDenFits⟩
  have rightFits := cross_product_fits rightNumFits rightDenFits
  step as ⟨rhs, rhsValue⟩
  step as ⟨momentExp, momentExpVal⟩
  step as ⟨volumeExp, volumeExpVal⟩
  step as ⟨twiceVolume, twiceVolumeVal⟩
  step as ⟨totalLeft, totalLeftVal⟩
  step as ⟨alphaExp, alphaExpVal⟩
  step as ⟨totalRight, totalRightVal⟩
  step as ⟨difference, differenceVal⟩
  have leftValue : lhs.val = leftCross moment volume alpha := by
    rw [lhsValue, leftNumVal, leftDenVal, leftCross]
    ring
  have rightValue : rhs.val = rightCross moment volume alpha := by
    rw [rhsValue, rightNumVal, rightDenVal, rightCross]
    ring
  have gapValue : difference.val = exponentDifference moment volume alpha := by
    rw [differenceVal, totalLeftVal, totalRightVal, twiceVolumeVal, momentExpVal, volumeExpVal, alphaExpVal]
    rfl
  rw [shifted_le_execution lhs rhs difference]
  simp only [bind_tc_ok, leftValue, rightValue, gapValue]
  by_cases ordered : ShiftedOrder (leftCross moment volume alpha) (rightCross moment volume alpha)
    (exponentDifference moment volume alpha) <;> simp [ordered, spec_ok]

private theorem check_invalid (moment volume alpha : Ratio) (invalid : ¬ ValidRatios moment volume alpha) :
    check_cube moment volume alpha = ok .InvalidRatio := by
  by_cases momentZero : moment.denominator = 0#u16
  · simp [check_cube, momentZero]
  by_cases volumeZero : volume.denominator = 0#u16
  · simp [check_cube, momentZero, volumeZero]
  by_cases alphaZero : alpha.denominator = 0#u16
  · simp [check_cube, momentZero, volumeZero, alphaZero]
  exact (invalid ⟨Nat.pos_of_ne_zero (fun h => momentZero (UScalar.eq_of_val_eq h)),
    Nat.pos_of_ne_zero (fun h => volumeZero (UScalar.eq_of_val_eq h)),
    Nat.pos_of_ne_zero (fun h => alphaZero (UScalar.eq_of_val_eq h))⟩).elim

/-- The real value represented by a ratio with a positive denominator. -/
noncomputable def decode (ratio : Ratio) : ℝ :=
  (ratio.numerator.val : ℝ) / (ratio.denominator.val : ℝ) * (2 : ℝ) ^ ratio.exponent.val

theorem decode_nonnegative (ratio : Ratio) : 0 ≤ decode ratio := by
  unfold decode
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le

private theorem shifted_order_real (lhs rhs : ℕ) (leftExp rightExp : ℤ) :
    ShiftedOrder lhs rhs (leftExp - rightExp) ↔
      (lhs : ℝ) * (2 : ℝ) ^ leftExp ≤ (rhs : ℝ) * (2 : ℝ) ^ rightExp := by
  let offset := min leftExp rightExp
  let leftShift := (leftExp - rightExp).toNat
  let rightShift := (-(leftExp - rightExp)).toNat
  have leftRebase : (leftShift : ℤ) + offset = leftExp := by
    dsimp [leftShift, offset]
    omega
  have rightRebase : (rightShift : ℤ) + offset = rightExp := by
    dsimp [rightShift, offset]
    omega
  have offsetPositive : 0 < (2 : ℝ) ^ offset := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have twoNonzero : (2 : ℝ) ≠ 0 := by norm_num
  change lhs * 2 ^ leftShift ≤ rhs * 2 ^ rightShift ↔ _
  calc
    _ ↔ (lhs : ℝ) * (2 : ℝ) ^ leftShift ≤ (rhs : ℝ) * (2 : ℝ) ^ rightShift := by
      exact_mod_cast (Iff.rfl : lhs * 2 ^ leftShift ≤ rhs * 2 ^ rightShift ↔ _)
    _ ↔ ((lhs : ℝ) * (2 : ℝ) ^ leftShift) * (2 : ℝ) ^ offset ≤
        ((rhs : ℝ) * (2 : ℝ) ^ rightShift) * (2 : ℝ) ^ offset :=
      (mul_le_mul_iff_left₀ offsetPositive).symm
    _ ↔ _ := by
      rw [mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ twoNonzero, ← zpow_add₀ twoNonzero, leftRebase, rightRebase]

private theorem binary_power (exponent : ℤ) (n : ℕ) :
    ((2 : ℝ) ^ exponent) ^ n = (2 : ℝ) ^ ((n : ℤ) * exponent) := by
  rw [← zpow_natCast, ← zpow_mul']

private theorem cube_order_iff (moment volume alpha : Ratio) (valid : ValidRatios moment volume alpha) :
    ShiftedOrder (leftCross moment volume alpha) (rightCross moment volume alpha)
      (exponentDifference moment volume alpha) ↔
        decode moment * decode volume ^ 2 ≤ decode alpha ^ 3 := by
  have momentDen : 0 < (moment.denominator.val : ℝ) := by exact_mod_cast valid.1
  have volumeDen : 0 < (volume.denominator.val : ℝ) := by exact_mod_cast valid.2.1
  have alphaDen : 0 < (alpha.denominator.val : ℝ) := by exact_mod_cast valid.2.2
  have twoNonzero : (2 : ℝ) ≠ 0 := by norm_num
  have leftForm : decode moment * decode volume ^ 2 =
      ((moment.numerator.val : ℝ) * (volume.numerator.val : ℝ) ^ 2 *
        (2 : ℝ) ^ (moment.exponent.val + 2 * volume.exponent.val)) /
          ((moment.denominator.val : ℝ) * (volume.denominator.val : ℝ) ^ 2) := by
    simp only [decode, mul_pow, div_pow, binary_power, Nat.cast_ofNat]
    rw [zpow_add₀ twoNonzero]
    field_simp [momentDen.ne', volumeDen.ne']
  have rightForm : decode alpha ^ 3 = ((alpha.numerator.val : ℝ) ^ 3 *
      (2 : ℝ) ^ (3 * alpha.exponent.val)) / (alpha.denominator.val : ℝ) ^ 3 := by
    simp only [decode, mul_pow, div_pow, binary_power, Nat.cast_ofNat]
    exact div_mul_eq_mul_div ..
  rw [exponentDifference, shifted_order_real, leftForm, rightForm,
    div_le_div_iff₀ (mul_pos momentDen (pow_pos volumeDen _)) (pow_pos alphaDen _)]
  simp only [leftCross, rightCross, Nat.cast_mul, Nat.cast_pow]
  ring_nf

/-- The mathematical verdict, including refusal of a zero denominator. -/
noncomputable def cubeVerdict (moment volume alpha : Ratio) : Verdict := by
  classical
  exact if ValidRatios moment volume alpha then
    if decode moment * decode volume ^ 2 ≤ decode alpha ^ 3 then .Certified else .Insufficient
  else .InvalidRatio

/-- Every machine input returns the mathematical verdict without arithmetic failure. -/
theorem check_cube_execution (moment volume alpha : Ratio) :
    check_cube moment volume alpha = ok (cubeVerdict moment volume alpha) := by
  classical
  unfold cubeVerdict
  by_cases valid : ValidRatios moment volume alpha
  · obtain ⟨verdict, run, value⟩ := spec_imp_exists (check_valid_spec moment volume alpha valid)
    rw [if_pos valid, run, value]
    simp only [cube_order_iff moment volume alpha valid]
  · rw [if_neg valid, check_invalid moment volume alpha valid]

/-- The captured checker certifies exactly the valid ratios satisfying the cube bound. -/
theorem check_cube_certified_iff (moment volume alpha : Ratio) :
    check_cube moment volume alpha = ok .Certified ↔
      ValidRatios moment volume alpha ∧ decode moment * decode volume ^ 2 ≤ decode alpha ^ 3 := by
  classical
  rw [check_cube_execution]
  unfold cubeVerdict
  by_cases valid : ValidRatios moment volume alpha
  · rw [if_pos valid]
    by_cases bound : decode moment * decode volume ^ 2 ≤ decode alpha ^ 3 <;> simp [valid, bound]
  · simp [valid]

/-- The retained cube uses moment 27/1792, volume one, and field fraction 1/4. -/
theorem retained_cube_certified :
    check_cube ⟨27#u16, 1792#u16, 0#i8⟩ ⟨1#u16, 1#u16, 0#i8⟩
      ⟨1#u16, 1#u16, (-2)#i8⟩ = ok .Certified := rfl

/-- The real cube bound obtained from the captured retained-cube check. -/
theorem retained_cube_check : (27 / 1792 : ℝ) * (1 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) ^ 3 := by
  have bound := ((check_cube_certified_iff _ _ _).mp retained_cube_certified).2
  have moment : decode ⟨27#u16, 1792#u16, 0#i8⟩ = 27 / 1792 := by
    norm_num [decode, show (27#u16 : U16).val = 27 from rfl,
      show (1792#u16 : U16).val = 1792 from rfl, show (0#i8 : I8).val = 0 from rfl]
  have volume : decode ⟨1#u16, 1#u16, 0#i8⟩ = 1 := by
    norm_num [decode, show (1#u16 : U16).val = 1 from rfl,
      show (0#i8 : I8).val = 0 from rfl]
  have alpha : decode ⟨1#u16, 1#u16, (-2)#i8⟩ = 1 / 4 := by
    norm_num [decode, show (1#u16 : U16).val = 1 from rfl,
      show ((-2)#i8 : I8).val = -2 from rfl]
  simpa only [moment, volume, alpha] using bound

end Max.SixthMomentNative

/-- info: 'Max.SixthMomentNative.check_cube_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SixthMomentNative.check_cube_execution

/-- info: 'Max.SixthMomentNative.retained_cube_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SixthMomentNative.retained_cube_check
