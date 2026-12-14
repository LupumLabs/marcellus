import Mhd.Generated.HallExchangeReplay
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-!
# Exact integer arithmetic for the extracted Hall guide exchange checks

The checkpoint operates on the full signed 16-bit domain. The interval and
midpoint numerators accept arbitrary signed 64-bit words. The record test
accepts every signed 32-bit candidate and unsigned 32-bit tolerance.
-/

namespace Mhd.HallExchangeReplayArithmetic

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallExchange.hall_exchange.kernel

set_option autoImplicit false

private theorem word_fits {ty : IScalarTy} {n b : ℤ}
    (h : |n| ≤ b) (fits : b ≤ IScalar.max ty) :
    IScalar.min ty ≤ n ∧ n ≤ IScalar.max ty := by
  have range : IScalar.min ty = -IScalar.max ty - 1 := by
    simp only [IScalar.min, IScalar.max]
    omega
  rw [abs_le] at h
  rw [range]
  omega

private theorem add_word {ty : IScalarTy} (x y : IScalar ty) {a b : ℤ}
    (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a + b ≤ IScalar.max ty := by norm_num [I64.max_eq, I128.max_eq]) :
    ∃ out : IScalar ty, x + y = ok out ∧ out.val = x.val + y.val ∧ |out.val| ≤ a + b := by
  have bound := (abs_add_le x.val y.val).trans (add_le_add hx hy)
  have range := word_fits bound fits
  obtain ⟨out, run, value⟩ := spec_imp_exists (IScalar.add_spec range.1 range.2)
  exact ⟨out, run, value, value ▸ bound⟩

private theorem sub_word {ty : IScalarTy} (x y : IScalar ty) {a b : ℤ}
    (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a + b ≤ IScalar.max ty := by norm_num [I64.max_eq, I128.max_eq]) :
    ∃ out : IScalar ty, x - y = ok out ∧ out.val = x.val - y.val ∧ |out.val| ≤ a + b := by
  have bound : |x.val - y.val| ≤ a + b := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add hx (by rwa [abs_neg]))
  have range := word_fits bound fits
  obtain ⟨out, run, value⟩ := spec_imp_exists (IScalar.sub_spec range.1 range.2)
  exact ⟨out, run, value, value ▸ bound⟩

private theorem mul_word {ty : IScalarTy} (x y : IScalar ty) {a b : ℤ}
    (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fits : a * b ≤ IScalar.max ty := by norm_num [I64.max_eq, I128.max_eq]) :
    ∃ out : IScalar ty, x * y = ok out ∧ out.val = x.val * y.val ∧ |out.val| ≤ a * b := by
  have bound : |x.val * y.val| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg y.val) ((abs_nonneg x.val).trans hx)
  have range := word_fits bound fits
  obtain ⟨out, run, value⟩ := spec_imp_exists (IScalar.mul_spec range.1 range.2)
  exact ⟨out, run, value, value ▸ bound⟩

private theorem widen16 (x : I16) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

private theorem widen32 (x : I32) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

private theorem widen64 (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem widenU32 (x : U32) : (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  have upper : x.val < 2 ^ 32 := x.bv.isLt
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x
    (by rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]; omega)

private theorem i16_bound (x : I16) : |(IScalar.cast .I64 x).val| ≤ 2 ^ 15 := by
  rw [widen16, abs_le]
  exact ⟨x.hmin, x.hmax.le⟩

private theorem i32_bound (x : I32) : |(IScalar.cast .I64 x).val| ≤ 2 ^ 31 := by
  rw [widen32, abs_le]
  exact ⟨x.hmin, x.hmax.le⟩

private theorem i64_bound (x : I64) : |(IScalar.cast .I128 x).val| ≤ 2 ^ 63 := by
  rw [widen64, abs_le]
  exact ⟨x.hmin, x.hmax.le⟩

private theorem u32_bound (x : U32) : |(UScalar.hcast .I64 x).val| ≤ 2 ^ 32 := by
  have upper : x.val < 2 ^ 32 := x.bv.isLt
  rw [widenU32, abs_le]
  omega

def normNumerator (x0 x1 x2 y0 y1 y2 : ℤ) : ℤ :=
  x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + y0 ^ 2 + y1 ^ 2 + y2 ^ 2

def aNumerator (x0 x1 x2 y0 y1 y2 : ℤ) : ℤ :=
  (x0 ^ 2 - x2 ^ 2) + 2 * x1 * (x2 - x0) + (y0 ^ 2 - y2 ^ 2) + 2 * y1 * (y2 - y0)

def bNumerator (x0 x1 x2 y0 y1 y2 : ℤ) : ℤ :=
  2 * (x0 * (y2 - y1) + x1 * (y0 - y2) + x2 * (y1 - y0))

/-- The squared norm and both exchange coefficients execute exactly for every checkpoint. -/
theorem checkpoint_spec (x0 x1 x2 y0 y1 y2 : I16) :
    ∃ norm a b : I64, checkpoint x0 x1 x2 y0 y1 y2 = ok (norm, a, b) ∧
      norm.val = normNumerator x0.val x1.val x2.val y0.val y1.val y2.val ∧
      a.val = aNumerator x0.val x1.val x2.val y0.val y1.val y2.val ∧
      b.val = bNumerator x0.val x1.val x2.val y0.val y1.val y2.val := by
  have x0Bound := i16_bound x0
  have x1Bound := i16_bound x1
  have x2Bound := i16_bound x2
  have y0Bound := i16_bound y0
  have y1Bound := i16_bound y1
  have y2Bound := i16_bound y2
  have two : (2#i64 : I64).val = 2 := rfl
  have twoBound : |(2#i64 : I64).val| ≤ 2 := by rw [two]; norm_num
  obtain ⟨_, x0SqRun, x0SqValue, x0SqBound⟩ := mul_word _ _ x0Bound x0Bound
  obtain ⟨_, x1SqRun, x1SqValue, x1SqBound⟩ := mul_word _ _ x1Bound x1Bound
  obtain ⟨_, x2SqRun, x2SqValue, x2SqBound⟩ := mul_word _ _ x2Bound x2Bound
  obtain ⟨_, y0SqRun, y0SqValue, y0SqBound⟩ := mul_word _ _ y0Bound y0Bound
  obtain ⟨_, y1SqRun, y1SqValue, y1SqBound⟩ := mul_word _ _ y1Bound y1Bound
  obtain ⟨_, y2SqRun, y2SqValue, y2SqBound⟩ := mul_word _ _ y2Bound y2Bound
  obtain ⟨_, norm2Run, norm2Value, norm2Bound⟩ := add_word _ _ x0SqBound x1SqBound
  obtain ⟨_, norm3Run, norm3Value, norm3Bound⟩ := add_word _ _ norm2Bound x2SqBound
  obtain ⟨_, norm4Run, norm4Value, norm4Bound⟩ := add_word _ _ norm3Bound y0SqBound
  obtain ⟨_, norm5Run, norm5Value, norm5Bound⟩ := add_word _ _ norm4Bound y1SqBound
  obtain ⟨norm, normRun, normValue, _⟩ := add_word _ _ norm5Bound y2SqBound
  obtain ⟨_, xDiagRun, xDiagValue, xDiagBound⟩ := sub_word _ _ x0SqBound x2SqBound
  obtain ⟨_, xTwiceRun, xTwiceValue, xTwiceBound⟩ := mul_word _ _ twoBound x1Bound
  obtain ⟨_, xDiffRun, xDiffValue, xDiffBound⟩ := sub_word _ _ x2Bound x0Bound
  obtain ⟨_, xMixedRun, xMixedValue, xMixedBound⟩ := mul_word _ _ xTwiceBound xDiffBound
  obtain ⟨_, xSumRun, xSumValue, xSumBound⟩ := add_word _ _ xDiagBound xMixedBound
  obtain ⟨_, yDiagRun, yDiagValue, yDiagBound⟩ := sub_word _ _ y0SqBound y2SqBound
  obtain ⟨_, partialARun, partialAValue, partialABound⟩ := add_word _ _ xSumBound yDiagBound
  obtain ⟨_, yTwiceRun, yTwiceValue, yTwiceBound⟩ := mul_word _ _ twoBound y1Bound
  obtain ⟨_, yDiffRun, yDiffValue, yDiffBound⟩ := sub_word _ _ y2Bound y0Bound
  obtain ⟨_, yMixedRun, yMixedValue, yMixedBound⟩ := mul_word _ _ yTwiceBound yDiffBound
  obtain ⟨a, aRun, aValue, _⟩ := add_word _ _ partialABound yMixedBound
  obtain ⟨_, y21Run, y21Value, y21Bound⟩ := sub_word _ _ y2Bound y1Bound
  obtain ⟨_, term0Run, term0Value, term0Bound⟩ := mul_word _ _ x0Bound y21Bound
  obtain ⟨_, y02Run, y02Value, y02Bound⟩ := sub_word _ _ y0Bound y2Bound
  obtain ⟨_, term1Run, term1Value, term1Bound⟩ := mul_word _ _ x1Bound y02Bound
  obtain ⟨_, firstTwoRun, firstTwoValue, firstTwoBound⟩ := add_word _ _ term0Bound term1Bound
  obtain ⟨_, y10Run, y10Value, y10Bound⟩ := sub_word _ _ y1Bound y0Bound
  obtain ⟨_, term2Run, term2Value, term2Bound⟩ := mul_word _ _ x2Bound y10Bound
  obtain ⟨_, sumRun, sumValue, sumBound⟩ := add_word _ _ firstTwoBound term2Bound
  obtain ⟨b, bRun, bValue, _⟩ := mul_word _ _ twoBound sumBound
  refine ⟨norm, a, b, ?_, ?_, ?_, ?_⟩
  · simp only [checkpoint, lift, bind_tc_ok, x0SqRun, x1SqRun, x2SqRun, y0SqRun, y1SqRun, y2SqRun,
      norm2Run, norm3Run, norm4Run, norm5Run, normRun, xDiagRun, xTwiceRun, xDiffRun, xMixedRun,
      xSumRun, yDiagRun, partialARun, yTwiceRun, yDiffRun, yMixedRun, aRun, y21Run, term0Run,
      y02Run, term1Run, firstTwoRun, y10Run, term2Run, sumRun, bRun]
  · simp only [normValue, norm5Value, norm4Value, norm3Value, norm2Value, x0SqValue, x1SqValue,
      x2SqValue, y0SqValue, y1SqValue, y2SqValue, widen16, normNumerator, pow_two]
  · simp only [aValue, partialAValue, xSumValue, xDiagValue, xMixedValue, yDiagValue, yMixedValue,
      xTwiceValue, yTwiceValue, xDiffValue, yDiffValue, x0SqValue, x2SqValue, y0SqValue, y2SqValue,
      two, widen16, aNumerator, pow_two]
  · simp only [bValue, sumValue, firstTwoValue, term0Value, term1Value, term2Value,
      y21Value, y02Value, y10Value, two, widen16, bNumerator]

def lowerNumerator (a b : ℤ) : ℤ :=
  (if a < 0 then 479426 else 479425) * a + (if b < 0 then -122417 else -122418) * b

def upperNumerator (a b : ℤ) : ℤ :=
  (if a < 0 then 479425 else 479426) * a + (if b < 0 then -122418 else -122417) * b

/-- Both directed bounds fit for all signed input words, including the minimum word. -/
theorem native_numerators_spec (a b : I64) :
    ∃ lower upper : I128, native_numerators a b = ok (lower, upper) ∧
      lower.val = lowerNumerator a.val b.val ∧ upper.val = upperNumerator a.val b.val := by
  let s : I128 × I128 := if IScalar.cast .I128 a < 0#i128
    then (479426#i128, 479425#i128) else (479425#i128, 479426#i128)
  let c : I128 × I128 := if IScalar.cast .I128 b < 0#i128
    then ((-122417)#i128, (-122418)#i128) else ((-122418)#i128, (-122417)#i128)
  have zero : (0#i128 : I128).val = 0 := rfl
  have sValue : s.1.val = (if a.val < 0 then 479426 else 479425) ∧
      s.2.val = (if a.val < 0 then 479425 else 479426) := by
    by_cases h : a.val < 0 <;> simp [s, IScalar.lt_equiv, zero, h]
  have cValue : c.1.val = (if b.val < 0 then -122417 else -122418) ∧
      c.2.val = (if b.val < 0 then -122418 else -122417) := by
    by_cases h : b.val < 0 <;> simp [c, IScalar.lt_equiv, zero, h]
  have sBound : |s.1.val| ≤ 479426 ∧ |s.2.val| ≤ 479426 := by
    rw [sValue.1, sValue.2]
    split <;> norm_num
  have cBound : |c.1.val| ≤ 122418 ∧ |c.2.val| ≤ 122418 := by
    rw [cValue.1, cValue.2]
    split <;> norm_num
  obtain ⟨_, loARun, loAValue, loABound⟩ := mul_word _ _ (i64_bound a) sBound.1
  obtain ⟨_, loBRun, loBValue, loBBound⟩ := mul_word _ _ (i64_bound b) cBound.1
  obtain ⟨lower, loRun, loValue, _⟩ := add_word _ _ loABound loBBound
  obtain ⟨_, hiARun, hiAValue, hiABound⟩ := mul_word _ _ (i64_bound a) sBound.2
  obtain ⟨_, hiBRun, hiBValue, hiBBound⟩ := mul_word _ _ (i64_bound b) cBound.2
  obtain ⟨upper, hiRun, hiValue, _⟩ := add_word _ _ hiABound hiBBound
  refine ⟨lower, upper, ?_, ?_, ?_⟩
  · simp only [native_numerators, lift, bind_tc_ok, ← apply_ite Result.ok]
    change (do
      let loA ← IScalar.cast .I128 a * s.1
      let loB ← IScalar.cast .I128 b * c.1
      let lo ← loA + loB
      let hiA ← IScalar.cast .I128 a * s.2
      let hiB ← IScalar.cast .I128 b * c.2
      let hi ← hiA + hiB
      ok (lo, hi)) = _
    simp only [loARun, loBRun, loRun, hiARun, hiBRun, hiRun, bind_tc_ok]
  · simp only [loValue, loAValue, loBValue, sValue.1, cValue.1, widen64, lowerNumerator,
      mul_comm a.val, mul_comm b.val]
  · simp only [hiValue, hiAValue, hiBValue, sValue.2, cValue.2, widen64, upperNumerator,
      mul_comm a.val, mul_comm b.val]

/-- Both products and the midpoint subtraction fit for all signed input words. -/
theorem midpoint_numerator_spec (a b : I64) :
    ∃ n : I128, midpoint_numerator a b = ok n ∧ n.val = 2528 * a.val - 512 * b.val := by
  have scaledA : (2528#i128 : I128).val = 2528 := rfl
  have scaledB : (512#i128 : I128).val = 512 := rfl
  have scaleABound : |(2528#i128 : I128).val| ≤ 2528 := by rw [scaledA]; norm_num
  have scaleBBound : |(512#i128 : I128).val| ≤ 512 := by rw [scaledB]; norm_num
  obtain ⟨_, aRun, aValue, aBound⟩ := mul_word _ _ scaleABound (i64_bound a)
  obtain ⟨_, bRun, bValue, bBound⟩ := mul_word _ _ scaleBBound (i64_bound b)
  obtain ⟨n, run, value, _⟩ := sub_word _ _ aBound bBound
  refine ⟨n, ?_, ?_⟩
  · simp only [midpoint_numerator, lift, bind_tc_ok, aRun, bRun, run]
  · simp only [value, aValue, bValue, scaledA, scaledB, widen64]

/-- Widening makes the candidate's absolute value and the subtraction total. -/
theorem native_record_fits_spec (candidate : I32) (tolerance : U32) :
    native_record_fits candidate tolerance =
      ok (decide (428517 + |candidate.val| ≤ (tolerance.val : ℤ))) := by
  have zero : (0#i64 : I64).val = 0 := rfl
  have threshold : (428517#i64 : I64).val = 428517 := rfl
  have biasExact : ∃ bias : I64,
      (if IScalar.cast .I64 candidate < 0#i64
        then -. IScalar.cast .I64 candidate else ok (IScalar.cast .I64 candidate)) = ok bias ∧
      bias.val = |candidate.val| ∧ |bias.val| ≤ 2 ^ 31 := by
    by_cases h : candidate.val < 0
    · have negFits : (IScalar.cast .I64 candidate).val ≠ IScalar.min .I64 := by
        have lower := (abs_le.mp (i32_bound candidate)).1
        rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
        omega
      obtain ⟨bias, run, value⟩ := spec_imp_exists (HNeg.hNeg.step (IScalar.cast .I64 candidate) negFits)
      refine ⟨bias, ?_, ?_, ?_⟩
      · simpa only [IScalar.lt_equiv, zero, widen32, if_pos h] using run
      · simpa only [widen32, abs_of_neg h] using value
      · simpa only [value, abs_neg] using i32_bound candidate
    · refine ⟨IScalar.cast .I64 candidate, ?_, ?_, i32_bound candidate⟩
      · simp only [IScalar.lt_equiv, zero, widen32, if_neg h]
      · rw [widen32, abs_of_nonneg (le_of_not_gt h)]
  obtain ⟨_, biasRun, biasValue, biasBound⟩ := biasExact
  obtain ⟨_, roomRun, roomValue, _⟩ := sub_word _ _ (u32_bound tolerance) biasBound
  simp only [native_record_fits, lift, bind_tc_ok, biasRun, roomRun, IScalar.le_equiv,
    threshold, roomValue, widenU32, biasValue, Result.ok.injEq, decide_eq_decide]
  omega

theorem native_record_fits_true_iff (candidate : I32) (tolerance : U32) :
    native_record_fits candidate tolerance = ok true ↔
      428517 + |candidate.val| ≤ (tolerance.val : ℤ) := by
  rw [native_record_fits_spec, Result.ok.injEq, decide_eq_true_eq]

theorem native_record_fits_false_iff (candidate : I32) (tolerance : U32) :
    native_record_fits candidate tolerance = ok false ↔
      (tolerance.val : ℤ) < 428517 + |candidate.val| := by
  rw [native_record_fits_spec, Result.ok.injEq, decide_eq_false_iff_not, not_le]

/-- info: 'Mhd.HallExchangeReplayArithmetic.checkpoint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkpoint_spec

/-- info: 'Mhd.HallExchangeReplayArithmetic.native_numerators_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_numerators_spec

/-- info: 'Mhd.HallExchangeReplayArithmetic.midpoint_numerator_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_numerator_spec

/-- info: 'Mhd.HallExchangeReplayArithmetic.native_record_fits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_record_fits_spec

/-- info: 'Mhd.HallExchangeReplayArithmetic.native_record_fits_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_record_fits_true_iff

/-- info: 'Mhd.HallExchangeReplayArithmetic.native_record_fits_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_record_fits_false_iff

end Mhd.HallExchangeReplayArithmetic
