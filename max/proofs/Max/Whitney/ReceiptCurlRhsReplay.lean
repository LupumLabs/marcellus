import Max.Generated.ReceiptCurlRhsSource
import Mathlib.Algebra.Order.Ring.Abs

/-! Exact arithmetic of the extracted receipt-to-curl right-hand side conversion. -/

namespace Max.ReceiptCurlRhsReplay

open Aeneas Aeneas.Std Result WP
open MaxReceiptCurlRhsSource.curl_budget.receipt.kernel

set_option autoImplicit false

private theorem widen_u32 (x : U32) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have bound : (x.val : ℤ) ≤ IScalar.max .I128 := by
    have small : x.val < 2 ^ 32 := x.bv.isLt
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x bound

private theorem scale_moment (moment : I64) (scale : U32) :
    ∃ product : I128, IScalar.cast .I128 moment * UScalar.hcast .I128 scale = ok product ∧
      product.val = moment.val * (scale.val : ℤ) := by
  have momentValue := IScalar.val_mod_pow_greater_numBits .I128 moment (by decide)
  have momentBound : moment.val.natAbs ≤ 2 ^ 63 := by
    have low : -(2 : ℤ) ^ 63 ≤ moment.val := moment.hmin
    have high : moment.val < (2 : ℤ) ^ 63 := moment.hmax
    have absolute : (moment.val.natAbs : ℤ) ≤ (2 : ℤ) ^ 63 := by
      rw [Int.natCast_natAbs, abs_le]
      omega
    exact_mod_cast absolute
  have scaleBound : scale.val ≤ 2 ^ 32 := scale.bv.isLt.le
  have productBound : (moment.val * (scale.val : ℤ)).natAbs ≤ (2 : Nat) ^ 95 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul momentBound scaleBound).trans (by decide)
  have absolute : ((moment.val * (scale.val : ℤ)).natAbs : ℤ) ≤ (2 : ℤ) ^ 95 := by
    exact_mod_cast productBound
  rw [Int.natCast_natAbs, abs_le] at absolute
  have fits :
      I128.min ≤ (IScalar.cast .I128 moment).val * (UScalar.hcast .I128 scale).val ∧
      (IScalar.cast .I128 moment).val * (UScalar.hcast .I128 scale).val ≤ I128.max := by
    rw [momentValue, widen_u32, I128.min_eq, I128.max_eq]
    omega
  obtain ⟨product, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨product, run, by rw [value, momentValue, widen_u32]⟩

private theorem i32_bounds (word : I32) :
    IScalar.min .I32 ≤ word.val ∧ word.val ≤ IScalar.max .I32 := by
  have ⟨low, high⟩ := word.hBounds
  rw [IScalar.min, IScalar.max]
  omega

private theorem dvd_of_row {d n b : ℤ} (row : b * d = n) : d ∣ n :=
  ⟨b, row.symm.trans (Int.mul_comm _ _)⟩

/-- Every positive denominator gives a verdict. A cleared value satisfies the signed row
equation. The other verdicts distinguish nonintegral quotients from unrepresentable integers. -/
theorem clear_rhs_spec (moment : I64) (denominator scale : U32)
    (denominatorPos : 0 < denominator.val) :
    ∃ out, clear_rhs moment denominator scale = ok out ∧
      match out with
      | .Inexact => ¬ ((denominator.val : ℤ) ∣ moment.val * (scale.val : ℤ))
      | .OutOfRange => ((denominator.val : ℤ) ∣ moment.val * (scale.val : ℤ)) ∧
          ∀ b : I32, b.val * (denominator.val : ℤ) ≠ moment.val * (scale.val : ℤ)
      | .Cleared b => b.val * (denominator.val : ℤ) = moment.val * (scale.val : ℤ) := by
  let n := moment.val * (scale.val : ℤ)
  let d : ℤ := denominator.val
  have divisorValue : (UScalar.hcast .I128 denominator).val = d := widen_u32 denominator
  have positive : 0 < d := by
    change 0 < (denominator.val : ℤ)
    exact_mod_cast denominatorPos
  have nonzero : (UScalar.hcast .I128 denominator).val ≠ 0 := by
    rw [divisorValue]
    exact positive.ne'
  obtain ⟨scaled, mulRun, scaledValue⟩ := scale_moment moment scale
  obtain ⟨remainder, remRun, remValue⟩ := spec_imp_exists (I128.rem_spec scaled nonzero)
  have remZero : remainder = 0#i128 ↔ d ∣ n := by
    rw [IScalar.eq_equiv, remValue, divisorValue, scaledValue]
    exact Int.dvd_iff_tmod_eq_zero.symm
  simp only [clear_rhs, lift, bind_tc_ok, mulRun, remRun, bne_iff_ne, ne_eq, remZero, ite_not]
  by_cases divides : d ∣ n
  · obtain ⟨rhs, divRun, rhsValue⟩ := spec_imp_exists
      (I128.div_spec (x := scaled) nonzero (by rw [divisorValue]; omega))
    have exactRow : rhs.val * d = n := by
      rw [rhsValue, scaledValue, divisorValue]
      exact Int.tdiv_mul_cancel_of_dvd divides
    let word := IScalar.cast .I32 rhs
    have roundtrip : IScalar.cast .I128 (IScalar.cast .I32 rhs) = rhs ↔
        IScalar.min .I32 ≤ rhs.val ∧ rhs.val ≤ IScalar.max .I32 := by
      rw [IScalar.eq_equiv,
        IScalar.val_mod_pow_greater_numBits .I128 (IScalar.cast .I32 rhs) (by decide)]
      constructor
      · intro equal
        rw [← equal]
        exact i32_bounds word
      · intro fits
        simpa only [lift, WP.spec_ok] using IScalar.cast_inBounds_spec .I32 rhs fits
    simp only [if_pos divides, divRun, bind_tc_ok, roundtrip]
    by_cases fits : IScalar.min .I32 ≤ rhs.val ∧ rhs.val ≤ IScalar.max .I32
    · have wordValue : word.val = rhs.val := by
        simpa only [lift, WP.spec_ok] using IScalar.cast_inBounds_spec .I32 rhs fits
      exact ⟨.Cleared word, if_pos fits, by simpa only [wordValue] using exactRow⟩
    · refine ⟨.OutOfRange, if_neg fits, divides, ?_⟩
      intro b row
      have equal : b.val = rhs.val := mul_right_cancel₀ positive.ne' (row.trans exactRow.symm)
      apply fits
      rw [← equal]
      exact i32_bounds b
  · exact ⟨.Inexact, if_neg divides, divides⟩

/-- A signed 32-bit value is returned exactly when it solves the row equation. -/
theorem clear_rhs_eq_cleared_iff (moment : I64) (denominator scale : U32)
    (denominatorPos : 0 < denominator.val) (b : I32) :
    clear_rhs moment denominator scale = ok (.Cleared b) ↔
      b.val * (denominator.val : ℤ) = moment.val * (scale.val : ℤ) := by
  obtain ⟨out, run, verdict⟩ := clear_rhs_spec moment denominator scale denominatorPos
  rw [run]
  cases out with
  | Inexact => exact iff_of_false (by simp) (fun row => verdict (dvd_of_row row))
  | OutOfRange => exact iff_of_false (by simp) (verdict.2 b)
  | Cleared rhs =>
    simp only [Result.ok.injEq, ReceiptRhsClearing.Cleared.injEq]
    constructor
    · rintro rfl
      exact verdict
    · intro row
      have nonzero : (denominator.val : ℤ) ≠ 0 := by exact_mod_cast denominatorPos.ne'
      exact IScalar.eq_imp _ _ (mul_right_cancel₀ nonzero (verdict.trans row.symm))

/-- Inexact clearing occurs exactly when the scaled moment has a nonzero signed remainder. -/
theorem clear_rhs_eq_inexact_iff (moment : I64) (denominator scale : U32)
    (denominatorPos : 0 < denominator.val) :
    clear_rhs moment denominator scale = ok .Inexact ↔
      ¬ ((denominator.val : ℤ) ∣ moment.val * (scale.val : ℤ)) := by
  obtain ⟨out, run, verdict⟩ := clear_rhs_spec moment denominator scale denominatorPos
  rw [run]
  cases out with
  | Inexact => simpa using verdict
  | OutOfRange => exact iff_of_false (by simp) (fun notDvd => notDvd verdict.1)
  | Cleared _ => exact iff_of_false (by simp) (fun notDvd => notDvd (dvd_of_row verdict))

/-- Out-of-range clearing occurs exactly for an integral right-hand side outside i32. -/
theorem clear_rhs_eq_out_of_range_iff (moment : I64) (denominator scale : U32)
    (denominatorPos : 0 < denominator.val) :
    clear_rhs moment denominator scale = ok .OutOfRange ↔
      ((denominator.val : ℤ) ∣ moment.val * (scale.val : ℤ)) ∧
        ∀ b : I32, b.val * (denominator.val : ℤ) ≠ moment.val * (scale.val : ℤ) := by
  obtain ⟨out, run, verdict⟩ := clear_rhs_spec moment denominator scale denominatorPos
  rw [run]
  cases out with
  | Inexact => exact iff_of_false (by simp) (fun failure => verdict failure.1)
  | OutOfRange => simpa using verdict
  | Cleared b => exact iff_of_false (by simp) (fun failure => failure.2 b verdict)

/-- In rational row coordinates, successful clearing preserves the signed receipt moment. -/
theorem clear_rhs_eq_cleared_iff_rat (moment : I64) (denominator scale : U32)
    (denominatorPos : 0 < denominator.val) (scalePos : 0 < scale.val) (b : I32) :
    clear_rhs moment denominator scale = ok (.Cleared b) ↔
      (b.val : ℚ) / (scale.val : ℚ) = (moment.val : ℚ) / (denominator.val : ℚ) := by
  have denNonzero : (denominator.val : ℚ) ≠ 0 := by exact_mod_cast denominatorPos.ne'
  have scaleNonzero : (scale.val : ℚ) ≠ 0 := by exact_mod_cast scalePos.ne'
  rw [clear_rhs_eq_cleared_iff moment denominator scale denominatorPos b,
    div_eq_div_iff scaleNonzero denNonzero]
  constructor <;> intro row <;> exact_mod_cast row

end Max.ReceiptCurlRhsReplay

/-- info: 'Max.ReceiptCurlRhsReplay.clear_rhs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlRhsReplay.clear_rhs_spec

/-- info: 'Max.ReceiptCurlRhsReplay.clear_rhs_eq_cleared_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlRhsReplay.clear_rhs_eq_cleared_iff

/-- info: 'Max.ReceiptCurlRhsReplay.clear_rhs_eq_inexact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlRhsReplay.clear_rhs_eq_inexact_iff

/-- info: 'Max.ReceiptCurlRhsReplay.clear_rhs_eq_out_of_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlRhsReplay.clear_rhs_eq_out_of_range_iff

/-- info: 'Max.ReceiptCurlRhsReplay.clear_rhs_eq_cleared_iff_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlRhsReplay.clear_rhs_eq_cleared_iff_rat
