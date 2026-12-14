import Navier.Grid3.XPatchWeightClamps
import Navier.PeriodicPatchTractionSource.WeightQuotient

/-! The finite tangent skip and the directed Q48 bounds for one sine difference. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.Grid3.XPatchIntegralWeights

open XPatchPressure XPatchWeightClamps
open NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights (PatchWeight3 quotient)
open core.convert.num

set_option autoImplicit false

private theorem widen_usize (word : Usize) : (UScalar.cast .U128 word).val = word.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have bound := word.hBounds
  cases System.Platform.numBits_eq <;> scalar_tac

/-- The exact arithmetic used by the period test fits and returns the divisibility flag. -/
theorem whole_period_returns (m : Usize) (num den : U32) (small : m.val ≤ 2 ^ 52) :
    ∃ whole : Bool,
      (do
        let product ← (UScalar.cast .U128 m) * (FromU128U32.from num)
        core.num.U128.is_multiple_of product (FromU128U32.from den)) = ok whole ∧
      (whole = true ↔ (m.val * num.val) % den.val = 0) := by
  have fits : (UScalar.cast .U128 m).val * (FromU128U32.from num).val ≤ U128.max := by
    rw [widen_usize, core.convert.num.FromU128U32.from_val_eq]
    exact (Nat.mul_le_mul small num.le_max).trans (by norm_num [U128.max, U128.numBits])
  obtain ⟨product, productCall, value⟩ := spec_imp_exists (U128.mul_spec fits)
  obtain ⟨whole, testCall, meaning⟩ := spec_imp_exists
    (core.num.U128.is_multiple_of.spec product (FromU128U32.from den))
  refine ⟨whole, by simp only [productCall, bind_tc_ok, testCall], ?_⟩
  rw [meaning, value, widen_usize, core.convert.num.FromU128U32.from_val_eq,
    core.convert.num.FromU128U32.from_val_eq]

theorem skipped_mode_zero {n : ℕ} (m : Usize) (num den : U32) (start : ℝ) (i : Fin n)
    (positive : 0 < den.val) (whole : (m.val * num.val) % den.val = 0) :
    integratedMode n m.val start ((num.val : ℝ) / den.val) i = 0 :=
  integratedMode_zero_of_divides start i positive (Nat.dvd_of_mod_eq_zero whole)

private abbrev Q : ℝ := 2 ^ 48

/-- Once the sine calls and integer operands are identified, the two selected
    directed quotients enclose the exact sine difference divided by `πm`. -/
theorem directed_mode_enclosed {n m : ℕ} (modePositive : 0 < m) (start span : ℝ) (i : Fin n)
    (first last : PatchWeight3) (loNum hiNum loDiv hiDiv lo hi : I128)
    (firstSine : (first.lower.val : ℝ) / Q ≤ Real.sin (angle n m start i) ∧
      Real.sin (angle n m start i) ≤ (first.upper.val : ℝ) / Q)
    (lastSine : (last.lower.val : ℝ) / Q ≤ Real.sin (angle n m (start + span) i) ∧
      Real.sin (angle n m (start + span) i) ≤ (last.upper.val : ℝ) / Q)
    (loNumerator : loNum.val = (last.lower.val - first.upper.val) * 2 ^ 48)
    (hiNumerator : hiNum.val = (last.upper.val - first.lower.val) * 2 ^ 48)
    (lowerDivisor : loDiv.val = 884279719003555 * (m : ℤ))
    (upperDivisor : hiDiv.val = 884279719003556 * (m : ℤ))
    (lowerCall : quotient loNum loDiv hiDiv false = ok lo)
    (upperCall : quotient hiNum loDiv hiDiv true = ok hi) :
    (lo.val : ℝ) / Q ≤ integratedMode n m start span i ∧
      integratedMode n m start span i ≤ (hi.val : ℝ) / Q := by
  have modeInt : 0 < (m : ℤ) := by exact_mod_cast modePositive
  have loPositive : 0 < loDiv.val := by rw [lowerDivisor]; positivity
  have loDivReal : (loDiv.val : ℝ) = 884279719003555 * (m : ℝ) := by
    rw [lowerDivisor]
    push_cast
    rfl
  have hiDivReal : (hiDiv.val : ℝ) = 884279719003556 * (m : ℝ) := by
    rw [upperDivisor]
    push_cast
    rfl
  have dlo : (loDiv.val : ℝ) ≤ Real.pi * Q * m :=
    loDivReal.symm ▸ (integral_denominator_bounds modePositive).1.le
  have dhi : Real.pi * Q * m ≤ (hiDiv.val : ℝ) :=
    hiDivReal.symm ▸ (integral_denominator_bounds modePositive).2.le
  have qlo := Navier.PeriodicPatchTractionSource.WeightQuotient.quotient_successful _ _ _ _ false _ loPositive dlo dhi lowerCall
  have qhi := Navier.PeriodicPatchTractionSource.WeightQuotient.quotient_successful _ _ _ _ true _ loPositive dlo dhi upperCall
  have scale (word : I128) (lastWord firstWord : I64)
      (numerator : word.val = (lastWord.val - firstWord.val) * 2 ^ 48) :
      ((word.val : ℝ) / (Real.pi * Q * m)) / Q =
        ((lastWord.val : ℝ) / Q - (firstWord.val : ℝ) / Q) / (Real.pi * m) := by
    rw [numerator]
    push_cast
    rw [show (281474976710656 : ℝ) = Q by norm_num]
    rw [show Real.pi * Q * (m : ℝ) = (Real.pi * m) * Q by ring,
      mul_div_mul_right _ _ (by positivity : Q ≠ 0), div_right_comm, sub_div]
  unfold integratedMode
  have frequency : 0 ≤ Real.pi * (m : ℝ) := (mul_pos Real.pi_pos (Nat.cast_pos.mpr modePositive)).le
  refine ⟨(div_le_div_of_nonneg_right qlo (by positivity : 0 ≤ Q)).trans ?_,
    (.trans ?_ (div_le_div_of_nonneg_right qhi (by positivity : 0 ≤ Q)))⟩
  · rw [scale _ _ _ loNumerator]
    exact div_le_div_of_nonneg_right (sub_le_sub lastSine.1 firstSine.2) frequency
  · rw [scale _ _ _ hiNumerator]
    exact div_le_div_of_nonneg_right (sub_le_sub lastSine.2 firstSine.1) frequency

end Navier.Grid3.XPatchIntegralWeights

/-- info: 'Navier.Grid3.XPatchIntegralWeights.whole_period_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchIntegralWeights.whole_period_returns

/-- info: 'Navier.Grid3.XPatchIntegralWeights.skipped_mode_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchIntegralWeights.skipped_mode_zero

/-- info: 'Navier.Grid3.XPatchIntegralWeights.directed_mode_enclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchIntegralWeights.directed_mode_enclosed
