import Max.Generated.TwoBathCovarianceSource
import Max.Frontiers.CertificateReplayArithmetic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Exact signed readouts and denominator arithmetic for the extracted two-bath kernel. -/

namespace Max.TwoBathCovarianceReadouts

open Aeneas Aeneas.Std Result WP
open MaxTwoBathCovarianceSource.two_bath_covariance.kernel (read_entry read_scales)
open CertificateReplayArithmetic (i32_abs u32_abs widen_i32 widen_u32)
open scoped BigOperators

set_option autoImplicit false

abbrev RowWords := Std.Array I32 2#usize

private def wordAt (row : RowWords) (i : Fin 2) : I32 :=
  row.val[i.val]'(by rw [row.property]; exact i.isLt)

/-- Signed emission-row entries in the captured order. -/
def rowValue (row : RowWords) (i : Fin 2) : ℤ := (wordAt row i).val

private theorem read_at (row : RowWords) (i : Fin 2) (index : Usize) (position : index.val = i.val) :
    row.index_usize index = ok (wordAt row i) := by
  have inside : index.val < row.val.length := by
    rw [position, row.property]
    exact i.isLt
  obtain ⟨out, run, value⟩ := spec_imp_exists (Array.index_usize_spec row index inside)
  exact run.trans (congrArg ok (by simpa only [wordAt, position] using value))

def hotNumerator (left right : RowWords) (first : U32) (cross : I32) (second : U32) : ℤ :=
  rowValue left 0 * rowValue right 0 * (first.val : ℤ) +
  rowValue left 0 * rowValue right 1 * cross.val +
  rowValue left 1 * rowValue right 0 * cross.val +
  rowValue left 1 * rowValue right 1 * (second.val : ℤ)

def totalNumerator (left right : RowWords) (denominator : U32) : ℤ :=
  (rowValue left 0 * rowValue right 0 + rowValue left 1 * rowValue right 1) * (denominator.val : ℤ)

def coldNumerator (left right : RowWords) (first : U32) (cross : I32) (second denominator : U32) : ℤ :=
  totalNumerator left right denominator - hotNumerator left right first cross second

def weightedNumerator (left right : RowWords) (first : U32) (cross : I32) (second denominator : U32)
    (cold hot : U16) : ℤ :=
  (cold.val : ℤ) * coldNumerator left right first cross second denominator +
    (hot.val : ℤ) * hotNumerator left right first cross second

def projectorNumerators (first : U32) (cross : I32) (second : U32) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(first.val : ℤ), cross.val; cross.val, (second.val : ℤ)]

theorem hotNumerator_eq_sum (left right : RowWords) (first : U32) (cross : I32) (second : U32) :
    hotNumerator left right first cross second =
      ∑ i : Fin 2, ∑ j : Fin 2,
        rowValue left i * projectorNumerators first cross second i j * rowValue right j := by
  simp [hotNumerator, projectorNumerators, Fin.sum_univ_two]
  ring

theorem totalNumerator_eq_sum (left right : RowWords) (denominator : U32) :
    totalNumerator left right denominator =
      (∑ i : Fin 2, rowValue left i * rowValue right i) * (denominator.val : ℤ) := by
  simp [totalNumerator, Fin.sum_univ_two]

private theorem fits_signed {z : ℤ} (small : z.natAbs ≤ 2 ^ 113) : I128.min ≤ z ∧ z ≤ I128.max := by
  have mag : (z.natAbs : ℤ) ≤ 2 ^ 113 := by exact_mod_cast small
  rw [Int.natCast_natAbs, abs_le] at mag
  rw [I128.min_eq, I128.max_eq]
  omega

private theorem multiply (x y : I128) {a b : ℕ}
    (hx : x.val.natAbs ≤ a) (hy : y.val.natAbs ≤ b) (safe : a * b ≤ 2 ^ 113) :
    ∃ z : I128, x * y = ok z ∧ z.val = x.val * y.val ∧ z.val.natAbs ≤ a * b := by
  have bound : (x.val * y.val).natAbs ≤ a * b := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx hy
  have fits := fits_signed (bound.trans safe)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨z, run, value, value ▸ bound⟩

private theorem add (x y : I128) {a b : ℕ}
    (hx : x.val.natAbs ≤ a) (hy : y.val.natAbs ≤ b) (safe : a + b ≤ 2 ^ 113) :
    ∃ z : I128, x + y = ok z ∧ z.val = x.val + y.val ∧ z.val.natAbs ≤ a + b := by
  have bound := (Int.natAbs_add_le x.val y.val).trans (Nat.add_le_add hx hy)
  have fits := fits_signed (bound.trans safe)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
  exact ⟨z, run, value, value ▸ bound⟩

private theorem subtract (x y : I128) {a b : ℕ}
    (hx : x.val.natAbs ≤ a) (hy : y.val.natAbs ≤ b) (safe : a + b ≤ 2 ^ 113) :
    ∃ z : I128, x - y = ok z ∧ z.val = x.val - y.val ∧ z.val.natAbs ≤ a + b := by
  have bound := (Int.natAbs_sub_le x.val y.val).trans (Nat.add_le_add hx hy)
  have fits := fits_signed (bound.trans safe)
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  exact ⟨z, run, value, value ▸ bound⟩

private theorem widen_u16 (x : U16) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have small : x.val < 2 ^ 16 := x.bv.isLt
  have fits : (x.val : ℤ) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x fits

private theorem i32_wide (x : I32) : (IScalar.cast .I128 x).val.natAbs ≤ 2 ^ 31 := by
  rw [widen_i32]
  exact i32_abs x

private theorem u32_wide (x : U32) : (UScalar.hcast .I128 x).val.natAbs ≤ 2 ^ 32 := by
  rw [widen_u32, Int.natAbs_natCast]
  exact u32_abs x

private theorem u16_wide (x : U16) : (UScalar.hcast .I128 x).val.natAbs ≤ 2 ^ 16 := by
  rw [widen_u16, Int.natAbs_natCast]
  exact (show x.val < 2 ^ 16 from x.bv.isLt).le

private theorem subtract_unsigned (x y : U32) :
    ∃ z : I128, UScalar.hcast .I128 x - UScalar.hcast .I128 y = ok z ∧
      z.val = (x.val : ℤ) - (y.val : ℤ) ∧ z.val.natAbs ≤ 2 ^ 32 := by
  have xSmall := u32_abs x
  have ySmall := u32_abs y
  have wide : ((((x.val : ℤ) - (y.val : ℤ)).natAbs : ℕ) : ℤ) ≤ 2 ^ 32 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  have bound : ((x.val : ℤ) - (y.val : ℤ)).natAbs ≤ 2 ^ 32 := by exact_mod_cast wide
  have fits := fits_signed (bound.trans (by decide))
  rw [← widen_u32 x, ← widen_u32 y] at fits
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  rw [widen_u32, widen_u32] at value
  exact ⟨z, run, value, value ▸ bound⟩

/-- Each raw signed or unsigned input word is accepted by the extracted read arithmetic,
and each output retains the exact signed numerator of its contraction. -/
theorem read_entry_spec (left right : RowWords) (first : U32) (cross : I32) (second denominator : U32)
    (cold hot : U16) :
    ∃ coldWord hotWord weightedWord : I128,
      read_entry left right first cross second denominator cold hot = ok (coldWord, hotWord, weightedWord) ∧
      coldWord.val = coldNumerator left right first cross second denominator ∧
      hotWord.val = hotNumerator left right first cross second ∧
      weightedWord.val = weightedNumerator left right first cross second denominator cold hot := by
  let l0 := IScalar.cast .I128 (wordAt left 0)
  let l1 := IScalar.cast .I128 (wordAt left 1)
  let r0 := IScalar.cast .I128 (wordAt right 0)
  let r1 := IScalar.cast .I128 (wordAt right 1)
  let crossWide := IScalar.cast .I128 cross
  let firstWide := UScalar.hcast .I128 first
  let secondWide := UScalar.hcast .I128 second
  let coldWide := UScalar.hcast .I128 cold
  let hotWide := UScalar.hcast .I128 hot
  obtain ⟨p00, run00, value00, size00⟩ := multiply l0 r0 (i32_wide _) (i32_wide _) (by decide)
  obtain ⟨p01, run01, value01, size01⟩ := multiply l0 r1 (i32_wide _) (i32_wide _) (by decide)
  obtain ⟨p10, run10, value10, size10⟩ := multiply l1 r0 (i32_wide _) (i32_wide _) (by decide)
  obtain ⟨p11, run11, value11, size11⟩ := multiply l1 r1 (i32_wide _) (i32_wide _) (by decide)
  obtain ⟨mixedPair, runPair, valuePair, sizePair⟩ := add p01 p10 size01 size10 (by decide)
  obtain ⟨mixed, runMixed, valueMixed, sizeMixed⟩ :=
    multiply mixedPair crossWide sizePair (i32_wide cross) (by decide)
  obtain ⟨diffFirst, runDiffFirst, valueDiffFirst, sizeDiffFirst⟩ :=
    subtract_unsigned denominator first
  obtain ⟨diffSecond, runDiffSecond, valueDiffSecond, sizeDiffSecond⟩ :=
    subtract_unsigned denominator second
  obtain ⟨coldFirst, runColdFirst, valueColdFirst, sizeColdFirst⟩ :=
    multiply p00 diffFirst size00 sizeDiffFirst (by decide)
  obtain ⟨coldPrefix, runColdPrefix, valueColdPrefix, sizeColdPrefix⟩ :=
    subtract coldFirst mixed sizeColdFirst sizeMixed (by decide)
  obtain ⟨coldSecond, runColdSecond, valueColdSecond, sizeColdSecond⟩ :=
    multiply p11 diffSecond size11 sizeDiffSecond (by decide)
  obtain ⟨coldWord, runCold, valueCold, sizeCold⟩ :=
    add coldPrefix coldSecond sizeColdPrefix sizeColdSecond (by decide)
  obtain ⟨hotFirst, runHotFirst, valueHotFirst, sizeHotFirst⟩ :=
    multiply p00 firstWide size00 (u32_wide first) (by decide)
  obtain ⟨hotPrefix, runHotPrefix, valueHotPrefix, sizeHotPrefix⟩ :=
    add hotFirst mixed sizeHotFirst sizeMixed (by decide)
  obtain ⟨hotSecond, runHotSecond, valueHotSecond, sizeHotSecond⟩ :=
    multiply p11 secondWide size11 (u32_wide second) (by decide)
  obtain ⟨hotWord, runHot, valueHot, sizeHot⟩ :=
    add hotPrefix hotSecond sizeHotPrefix sizeHotSecond (by decide)
  obtain ⟨weightedCold, runWeightedCold, valueWeightedCold, sizeWeightedCold⟩ :=
    multiply coldWide coldWord (u16_wide cold) sizeCold (by decide)
  obtain ⟨weightedHot, runWeightedHot, valueWeightedHot, sizeWeightedHot⟩ :=
    multiply hotWide hotWord (u16_wide hot) sizeHot (by decide)
  obtain ⟨weightedWord, runWeighted, valueWeighted, _⟩ :=
    add weightedCold weightedHot sizeWeightedCold sizeWeightedHot (by decide)
  have coldEq : coldWord.val = coldNumerator left right first cross second denominator := by
    simp only [valueCold, valueColdPrefix, valueColdFirst, valueColdSecond, valueDiffFirst, valueDiffSecond,
      valueMixed, valuePair, value00, value01, value10, value11, l0, l1, r0, r1, crossWide, widen_i32,
      coldNumerator, totalNumerator, hotNumerator, rowValue]
    ring
  have hotEq : hotWord.val = hotNumerator left right first cross second := by
    simp only [valueHot, valueHotPrefix, valueHotFirst, valueHotSecond, valueMixed, valuePair,
      value00, value01, value10, value11, l0, l1, r0, r1, crossWide, firstWide, secondWide, widen_i32,
      widen_u32, hotNumerator, rowValue]
    ring
  refine ⟨coldWord, hotWord, weightedWord, ?_, coldEq, hotEq, ?_⟩
  · dsimp only [l0, l1, r0, r1] at run00 run01 run10 run11
    dsimp only [crossWide] at runMixed
    dsimp only [firstWide, secondWide] at runHotFirst runHotSecond
    dsimp only [coldWide, hotWide] at runWeightedCold runWeightedHot
    simp only [read_entry, read_at left 0 0#usize rfl, read_at left 1 1#usize rfl,
      read_at right 0 0#usize rfl, read_at right 1 1#usize rfl, lift, bind_tc_ok,
      run00, run01, run10, run11, runPair, runMixed, runDiffFirst, runDiffSecond,
      runColdFirst, runColdPrefix, runColdSecond, runCold, runHotFirst, runHotPrefix, runHotSecond, runHot,
      runWeightedCold, runWeightedHot, runWeighted]
  · rw [valueWeighted, valueWeightedCold, valueWeightedHot, coldEq, hotEq]
    simp only [weightedNumerator, coldWide, hotWide, widen_u16]

private theorem multiply_unsigned (x y : U128) {a b : ℕ}
    (hx : x.val < a) (hy : y.val < b) (safe : a * b ≤ 2 ^ 112) :
    ∃ z : U128, x * y = ok z ∧ z.val = x.val * y.val ∧ z.val < a * b := by
  have small := Nat.mul_lt_mul_of_lt_of_lt hx hy
  have fits : x.val * y.val ≤ U128.max :=
    small.le.trans (safe.trans (by rw [U128.max_eq]; decide))
  obtain ⟨z, run, value⟩ := spec_imp_exists (U128.mul_spec fits)
  exact ⟨z, run, value, value ▸ small⟩

/-- The unweighted and weighted denominators execute exactly for every raw scale word. -/
theorem read_scales_spec (frame projector : U32) (variance : U16) :
    ∃ gram weighted : U128, read_scales frame projector variance = ok (gram, weighted) ∧
      gram.val = frame.val * frame.val * projector.val ∧
      weighted.val = frame.val * frame.val * projector.val * variance.val ∧
      gram.val < 2 ^ 96 ∧ weighted.val < 2 ^ 112 := by
  let f := UScalar.cast .U128 frame
  let p := UScalar.cast .U128 projector
  let v := UScalar.cast .U128 variance
  have fVal : f.val = frame.val := UScalar.cast_val_mod_pow_greater_numBits_eq .U128 frame (by decide)
  have pVal : p.val = projector.val := UScalar.cast_val_mod_pow_greater_numBits_eq .U128 projector (by decide)
  have vVal : v.val = variance.val := UScalar.cast_val_mod_pow_greater_numBits_eq .U128 variance (by decide)
  have fSmall : f.val < 2 ^ 32 := fVal ▸ frame.bv.isLt
  have pSmall : p.val < 2 ^ 32 := pVal ▸ projector.bv.isLt
  have vSmall : v.val < 2 ^ 16 := vVal ▸ variance.bv.isLt
  obtain ⟨square, runSquare, valueSquare, sizeSquare⟩ := multiply_unsigned f f fSmall fSmall (by decide)
  obtain ⟨gram, runGram, valueGram, sizeGram⟩ := multiply_unsigned square p sizeSquare pSmall (by decide)
  obtain ⟨weighted, runWeighted, valueWeighted, sizeWeighted⟩ :=
    multiply_unsigned gram v sizeGram vSmall (by decide)
  refine ⟨gram, weighted, ?_, ?_, ?_, sizeGram, sizeWeighted⟩
  · dsimp only [f, p, v] at runSquare runGram runWeighted
    simp only [read_scales, lift, bind_tc_ok, runSquare, runGram, runWeighted]
  · rw [valueGram, valueSquare, fVal, pVal]
  · rw [valueWeighted, valueGram, valueSquare, fVal, pVal, vVal]

end Max.TwoBathCovarianceReadouts
