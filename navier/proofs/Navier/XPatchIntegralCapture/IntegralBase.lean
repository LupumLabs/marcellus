import Navier.XPatchIntegralCapture.IntegralFinish
import Navier.XPatchIntegralCapture.IntegralControl

/-! Exact span operands and outward initial signed totals. -/

open Aeneas Aeneas.Std Result WP NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.IntegralBase

open cartesian.stokes3.stress.patch (TurnSpan3)
open cartesian.stokes3.stress.patch.weights (SCALE ceil)
open Navier.Grid3.XPatchPressure (integral StoredWeight)
open Navier.Grid3.XPatchWeightClamps (integral_full_turn integral_abs_le_span)

set_option autoImplicit false

local notation "Q" => (2 : ℝ)^48
local notation "scaleWord" => 281474976710656#i128

noncomputable def spanValue (span : TurnSpan3) : ℝ := (span.numerator.val : ℝ)/span.denominator.val

structure Base (span : TurnSpan3) (n d lower upper : I128) : Prop where
  lowerCap : -(2^48) ≤ lower.val ∧ lower.val ≤ 2^48
  upperCap : 0 ≤ upper.val ∧ upper.val ≤ 2^48
  lowerOut : (lower.val : ℝ)/Q ≤ spanValue span
  upperOut : spanValue span ≤ (upper.val : ℝ)/Q
  ceilCall : ceil n d = ok upper

private theorem cast_u32 (word : U32) :
    ∃ out, I128.Insts.CoreConvertFromU32.from word = ok out ∧ out.val = (word.val : ℤ) := by
  have small : (word.val : ℤ) ≤ 4294967295 := by exact_mod_cast word.le_max
  have nonnegative : 0 ≤ (word.val : ℤ) := Int.natCast_nonneg _
  exact DirectedDivision.signed_word (word.val : ℤ) (by omega) (by omega)

theorem base_returns (span : TurnSpan3)
    (positive : 0 < span.numerator.val) (unit : span.numerator.val ≤ span.denominator.val) :
    SCALE = ok scaleWord ∧
    ∃ numWord numerator denominator lower upper : I128,
      I128.Insts.CoreConvertFromU32.from span.numerator = ok numWord ∧
      numWord * scaleWord = ok numerator ∧
      I128.Insts.CoreConvertFromU32.from span.denominator = ok denominator ∧
      core.num.I128.div_euclid numerator denominator = ok lower ∧ Base span numerator denominator lower upper := by
  have scale : SCALE = ok scaleWord := by with_unfolding_all rfl
  obtain ⟨numWord,numCast,numVal⟩ := cast_u32 span.numerator
  obtain ⟨denominator,denCast,denVal⟩ := cast_u32 span.denominator
  have denPositive : 0 < denominator.val := by rw [denVal]; exact_mod_cast positive.trans_le unit
  have numNonneg : 0 ≤ numWord.val := by rw [numVal]; positivity
  have numAtMostDen : numWord.val ≤ denominator.val := by rw [numVal,denVal]; exact_mod_cast unit
  have numCap : numWord.val ≤ 4294967295 := by rw [numVal]; exact_mod_cast span.numerator.le_max
  obtain ⟨numerator,multiplied,numeratorVal⟩ := spec_imp_exists
    (I128.mul_spec (x := numWord) (y := scaleWord) (by scalar_tac) (by scalar_tac))
  change numerator.val = numWord.val * 2^48 at numeratorVal
  have numeratorBound : numerator.val ≤ (2^48)*denominator.val := by
    rw [numeratorVal, mul_comm numWord.val]
    exact mul_le_mul_of_nonneg_left numAtMostDen (by positivity)
  have nonnegative : 0 ≤ numerator.val := by rw [numeratorVal]; positivity
  have low : -(2^48*denominator.val) ≤ numerator.val := by
    linarith only [nonnegative,mul_nonneg (by norm_num : (0:ℤ) ≤ 2^48) denPositive.le]
  have numeratorFits : -(2^118) ≤ numerator.val ∧ numerator.val ≤ 2^118 := by
    rw [numeratorVal]
    omega
  obtain ⟨lower,loCall,_,loFit,loBound⟩ :=
    DirectedDivision.floor_returns numerator denominator (2^48) denPositive (by norm_num) low numeratorBound
  obtain ⟨upper,hiCall,hiFit,hiBound⟩ := DirectedDivision.ceil_returns numerator denominator
    (2^48) denPositive (by norm_num) numeratorFits low numeratorBound
  have denReal : 0 < (denominator.val : ℝ) := by exact_mod_cast denPositive
  have nonnegativeReal : 0 ≤ (numerator.val : ℝ) := by exact_mod_cast nonnegative
  have hiNonnegative : 0 ≤ upper.val := by
    exact_mod_cast (div_nonneg nonnegativeReal denReal.le).trans hiBound
  have value : ((numerator.val : ℝ)/denominator.val)/Q = spanValue span := by
    rw [numeratorVal,numVal,denVal]
    push_cast
    rw [show (281474976710656 : ℝ) = Q by norm_num, div_right_comm, mul_div_cancel_right₀ _ (by positivity : Q ≠ 0)]
    rfl
  refine ⟨scale,numWord,numerator,denominator,lower,upper,numCast,multiplied,denCast,loCall,
    loFit,⟨hiNonnegative,hiFit.2⟩,?_,?_,hiCall⟩
  · rw [← value]
    exact div_le_div_of_nonneg_right loBound (by positivity)
  · rw [← value]
    exact div_le_div_of_nonneg_right hiBound (by positivity)

theorem total_return (span : TurnSpan3) (numerator denominator baseLow baseHigh lower upper : I128)
    (base : Base span numerator denominator baseLow baseHigh) (count : Usize) (start : ℝ) (index : Fin count.val)
    (spanNonneg : 0 ≤ spanValue span)
    (loCap : -(2^118) ≤ lower.val ∧ lower.val ≤ 2^118)
    (hiCap : -(2^118) ≤ upper.val ∧ upper.val ≤ 2^118)
    (lo : ((lower.val : ℝ)/count.val)/Q ≤ integral count.val start (spanValue span) index)
    (hi : integral count.val start (spanValue span) index ≤ ((upper.val : ℝ)/count.val)/Q) :
    ∃ weight, IntegralFinish.finish count lower upper baseHigh = ok weight ∧
      StoredWeight.contains ⟨weight.lower,weight.upper⟩ (integral count.val start (spanValue span) index) := by
  have positive : 0 < count.val := Nat.zero_lt_of_lt index.isLt
  obtain ⟨left,right⟩ := abs_le.mp (integral_abs_le_span positive start _ spanNonneg index)
  exact IntegralFinish.finish_enclosed count lower upper baseHigh _ positive loCap hiCap base.upperCap lo hi
    ⟨by simpa only [neg_div] using (neg_le_neg base.upperOut).trans left, right.trans base.upperOut⟩

theorem full_turn_return (span : TurnSpan3) (numerator denominator baseLow baseHigh : I128)
    (base : Base span numerator denominator baseLow baseHigh) (count : Usize) (start : ℝ) (index : Fin count.val)
    (whole : spanValue span = 1) :
    ∃ weight, IntegralFinish.finish count baseLow baseHigh baseHigh = ok weight ∧
      StoredWeight.contains ⟨weight.lower,weight.upper⟩ (integral count.val start (spanValue span) index) := by
  have lo : ((baseLow.val : ℝ)/count.val)/Q ≤ integral count.val start (spanValue span) index := by
    rw [div_div, mul_comm, ← div_div, whole, integral_full_turn]
    exact div_le_div_of_nonneg_right (base.lowerOut.trans_eq whole) (by positivity)
  have hi : integral count.val start (spanValue span) index ≤ ((baseHigh.val : ℝ)/count.val)/Q := by
    rw [div_div, mul_comm, ← div_div, whole, integral_full_turn]
    exact div_le_div_of_nonneg_right (whole.symm.le.trans base.upperOut) (by positivity)
  exact total_return span numerator denominator baseLow baseHigh baseLow baseHigh base count start index
    (by rw [whole]; norm_num) (by have := base.lowerCap; omega) (by have := base.upperCap; omega) lo hi

end Navier.XPatchIntegralCapture.IntegralBase

/-- info: 'Navier.XPatchIntegralCapture.IntegralBase.base_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralBase.base_returns

/-- info: 'Navier.XPatchIntegralCapture.IntegralBase.full_turn_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralBase.full_turn_return
