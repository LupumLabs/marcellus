import Max.Geometry.RotationPolygonWordsBase
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Decoding and exact arithmetic for the compiler's two-lane signed intermediate. -/

namespace Max.RotationPolygonCompileArithmetic

open Aeneas Aeneas.Std Result WP
open MaxRotationPolygonSource.rotation_polygon.compiler
open RotationPolygonWords (wordValue)

set_option autoImplicit false

abbrev laneBase : ℤ := 2 ^ 64

theorem abs64 (a : I64) : |a.val| ≤ 2 ^ 63 := by
  apply abs_le.2
  constructor <;> scalar_tac

private theorem abs128 (a : I128) : |a.val| ≤ 2 ^ 127 := by
  apply abs_le.2
  constructor <;> scalar_tac

private theorem tmod_abs_lt (a : ℤ) : |a.tmod laneBase| < laneBase := by
  rw [Int.abs_eq_natAbs, Int.natAbs_tmod]
  have h := Nat.mod_lt a.natAbs (by decide : 0 < laneBase.natAbs)
  exact Int.ofNat_lt.mpr h

private theorem tdiv_abs_le {a : ℤ} {k : ℕ} (h : |a| ≤ (k : ℤ)) :
    |a.tdiv laneBase| ≤ ((k / (2 ^ 64) : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs] at h
  rw [Int.abs_eq_natAbs, Int.natAbs_tdiv]
  exact_mod_cast Nat.div_le_div_right (show a.natAbs ≤ k by exact_mod_cast h)

private theorem product_bounds (a : I64) (b : I128) :
    |a.val * b.val.tmod laneBase| ≤ 2 ^ 127 - 1 ∧
    |a.val * b.val.tdiv laneBase| ≤ 2 ^ 126 := by
  have hrem : |b.val.tmod laneBase| ≤ 2 ^ 64 - 1 :=
    Int.le_sub_one_of_lt (tmod_abs_lt b.val)
  have hquot : |b.val.tdiv laneBase| ≤ 2 ^ 63 :=
    tdiv_abs_le (k := 2 ^ 127) (abs128 b)
  constructor <;> rw [abs_mul]
  · exact (mul_le_mul (abs64 a) hrem (abs_nonneg _) (by decide)).trans (by decide)
  · exact (mul_le_mul (abs64 a) hquot (abs_nonneg _) (by decide)).trans (by decide)

private theorem partial_product_bounds (a : I64) (b : I128) :
    |a.val * b.val.tdiv laneBase + (a.val * b.val.tmod laneBase).tdiv laneBase|
      ≤ 2 ^ 126 + 2 ^ 63 := by
  refine (abs_add_le _ _).trans (add_le_add (product_bounds a b).2 ?_)
  apply le_trans (tdiv_abs_le (k := 2 ^ 127) _)
  · decide
  · exact (product_bounds a b).1.trans (by decide)

theorem fit128 {n : ℤ} (h : |n| ≤ 2 ^ 127 - 1) :
    I128.min ≤ n ∧ n ≤ I128.max := by
  rw [I128.min_eq, I128.max_eq]
  obtain ⟨lower, upper⟩ := abs_le.1 h
  omega

theorem cast_i64 (x : I64) :
    lift (IScalar.cast .I128 x) ⦃ z => z.val = x.val ⦄ :=
  IScalar.cast_inBounds_spec .I128 x (by constructor <;> scalar_tac)

theorem cast_u64 (x : U64) :
    lift (UScalar.hcast .I128 x) ⦃ z => z.val = x.val ⦄ :=
  UScalar.hcast_inBounds_spec .I128 x (by scalar_tac)

private theorem cast_to_u64 (x : I128) (hx : 0 ≤ x.val) (hTop : x.val < laneBase) :
    lift (IScalar.hcast .U64 x) ⦃ z => (z.val : ℤ) = x.val ⦄ := by
  exact IScalar.hcast_inBounds_spec .U64 x ⟨hx, by
    simp only [UScalar.max_UScalarTy_U64_eq, U64.max_eq, Nat.cast_ofNat]
    exact Int.le_sub_one_of_lt hTop⟩

private theorem limb_radix_value : LIMB_RADIX.val = laneBase := by
  rw [LIMB_RADIX]; rfl

private theorem div_by_base (x : I128) :
    (x / LIMB_RADIX) ⦃ y => y.val = x.val.tdiv laneBase ⦄ := by
  simpa only [limb_radix_value] using (I128.div_spec (x := x) (y := LIMB_RADIX)
    (by rw [limb_radix_value]; decide)
    (fun h => by rw [limb_radix_value] at h; exact (by decide : laneBase ≠ -1) h.2))

private theorem rem_by_base (x : I128) :
    (x % LIMB_RADIX) ⦃ y => y.val = x.val.tmod laneBase ⦄ := by
  simpa only [limb_radix_value] using
    (I128.rem_spec x (y := LIMB_RADIX) (by rw [limb_radix_value]; decide))

def gridWideValue (w : GridWide) : ℤ := w.high.val * laneBase + w.low.val

private theorem normalize_spec (high low : I128) (hhi : I128.min < high.val)
    (hlo : |low.val| < laneBase) :
    ∃ out, GridWide.normalize high low = ok out ∧ gridWideValue out = high.val * laneBase + low.val := by
  obtain ⟨lowLower, lowUpper⟩ := abs_lt.1 hlo
  by_cases neg : low.val < 0
  · have branch : low < 0#i128 := neg
    obtain ⟨hi, hiRun, hiVal⟩ := spec_imp_exists (I128.sub_spec (x := high) (y := 1#i128)
      (by change I128.min ≤ high.val - 1; omega) (by change high.val - 1 ≤ I128.max; scalar_tac))
    change hi.val = high.val - 1 at hiVal
    have fits := fit128 (n := low.val + laneBase) (abs_le.2 ⟨by omega, by
      have : laneBase ≤ (2 : ℤ) ^ 127 - 1 := by decide
      omega⟩)
    obtain ⟨lo, loRun, loVal⟩ := spec_imp_exists (I128.add_spec (x := low) (y := LIMB_RADIX)
      (limb_radix_value ▸ fits.1) (limb_radix_value ▸ fits.2))
    rw [limb_radix_value] at loVal
    obtain ⟨bits, bitsRun, bitsVal⟩ := spec_imp_exists (cast_to_u64 lo (by omega) (by omega))
    refine ⟨⟨hi, bits⟩, by simp [GridWide.normalize, branch, hiRun, loRun, bitsRun], ?_⟩
    simp only [gridWideValue, hiVal, bitsVal, loVal]
    ring
  · have branch : ¬ low < 0#i128 := neg
    obtain ⟨bits, bitsRun, bitsVal⟩ := spec_imp_exists (cast_to_u64 low (by omega) lowUpper)
    exact ⟨⟨high, bits⟩, by simp [GridWide.normalize, branch, bitsRun],
      by simp [gridWideValue, bitsVal]⟩

/-- The signed product fits in two lanes for any native inputs. -/
theorem grid_product_spec (a : I64) (b : I128) :
    ∃ out, GridWide.product a b = ok out ∧ gridWideValue out = a.val * b.val := by
  obtain ⟨wideA, castRun, castValue⟩ := spec_imp_exists (cast_i64 a)
  obtain ⟨bRem, bRemRun, bRemValue⟩ := spec_imp_exists (rem_by_base b)
  obtain ⟨bQuot, bQuotRun, bQuotValue⟩ := spec_imp_exists (div_by_base b)
  have loBound : I128.min ≤ wideA.val * bRem.val ∧ wideA.val * bRem.val ≤ I128.max := by
    rw [castValue, bRemValue]
    exact fit128 (product_bounds a b).1
  have hiBound : I128.min ≤ wideA.val * bQuot.val ∧ wideA.val * bQuot.val ≤ I128.max := by
    rw [castValue, bQuotValue]
    exact fit128 ((product_bounds a b).2.trans (by decide))
  obtain ⟨lo, loRun, loValue⟩ := spec_imp_exists (I128.mul_spec loBound.1 loBound.2)
  obtain ⟨hi, hiRun, hiValue⟩ := spec_imp_exists (I128.mul_spec hiBound.1 hiBound.2)
  obtain ⟨loQuot, loQuotRun, loQuotValue⟩ := spec_imp_exists (div_by_base lo)
  obtain ⟨loRem, loRemRun, loRemValue⟩ := spec_imp_exists (rem_by_base lo)
  have partialBound : |hi.val + loQuot.val| ≤ 2 ^ 126 + 2 ^ 63 := by
    rw [hiValue, loQuotValue, loValue, castValue, bQuotValue, bRemValue]
    exact partial_product_bounds a b
  have sumFit := fit128 (partialBound.trans (by decide : (2 : ℤ) ^ 126 + 2 ^ 63 ≤ 2 ^ 127 - 1))
  obtain ⟨sum, sumRun, sumValue⟩ := spec_imp_exists (I128.add_spec sumFit.1 sumFit.2)
  have hiFits : I128.min < sum.val := by
    rw [I128.min_eq, sumValue]
    linarith only [(abs_le.1 partialBound).1]
  have loFits : |loRem.val| < laneBase := by rw [loRemValue]; exact tmod_abs_lt _
  obtain ⟨out, outRun, outValue⟩ := normalize_spec sum loRem hiFits loFits
  refine ⟨out, by simp [GridWide.product, castRun, bRemRun, bQuotRun, loRun, hiRun,
    loQuotRun, loRemRun, sumRun, outRun], ?_⟩
  rw [outValue, sumValue, hiValue, loQuotValue, loRemValue, castValue, bQuotValue]
  calc
    (a.val * b.val.tdiv laneBase + lo.val.tdiv laneBase) * laneBase + lo.val.tmod laneBase =
        a.val * (laneBase * b.val.tdiv laneBase) + lo.val := by
      generalize hq : lo.val.tdiv laneBase = q
      generalize hr : lo.val.tmod laneBase = r
      have h := Int.mul_tdiv_add_tmod lo.val laneBase
      rw [hq, hr] at h
      rw [← h]
      ring
    _ = a.val * b.val := by
      rw [loValue, castValue, bRemValue, ← mul_add, Int.mul_tdiv_add_tmod]

private theorem low_bound (lo : U64) : (lo.val : ℤ) < laneBase := by
  exact Int.ofNat_lt.mpr (U64.lt_succ_max lo)

private theorem high_bound {w : GridWide} {cap : ℤ}
    (bounded : |gridWideValue w| ≤ cap * laneBase) :
    |w.high.val| ≤ cap := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 bounded
  have low := low_bound w.low
  apply abs_le.2
  simp only [gridWideValue] at hlo hhi
  unfold laneBase at *
  norm_num at hlo hhi low
  omega

/-- Subtraction uses a signed low-lane difference and transfers its borrow. -/
theorem grid_subtract_spec (left right : GridWide)
    (hl : |gridWideValue left| ≤ 2 ^ 125 * laneBase)
    (hr : |gridWideValue right| ≤ 2 ^ 125 * laneBase) :
    ∃ out, GridWide.subtract left right = ok out ∧
      gridWideValue out = gridWideValue left - gridWideValue right := by
  obtain ⟨loL, loLRun, loLValue⟩ := spec_imp_exists (cast_u64 left.low)
  obtain ⟨loR, loRRun, loRValue⟩ := spec_imp_exists (cast_u64 right.low)
  have lowDiff : |loL.val - loR.val| < laneBase := by
    rw [loLValue, loRValue]
    apply abs_lt.2
    have hl := low_bound left.low
    have hr := low_bound right.low
    omega
  have highDiff : |left.high.val - right.high.val| ≤ 2 ^ 126 := by
    have l := abs_le.1 (high_bound hl)
    have r := abs_le.1 (high_bound hr)
    exact abs_le.2 (by omega)
  have lowFit := fit128 (show |loL.val - loR.val| ≤ 2 ^ 127 - 1 by
    exact lowDiff.le.trans (by decide))
  have highFit := fit128 (highDiff.trans (by decide : (2 : ℤ) ^ 126 ≤ 2 ^ 127 - 1))
  obtain ⟨lo, loRun, loValue⟩ := spec_imp_exists (I128.sub_spec lowFit.1 lowFit.2)
  obtain ⟨hi, hiRun, hiValue⟩ := spec_imp_exists (I128.sub_spec highFit.1 highFit.2)
  obtain ⟨out, outRun, outValue⟩ := normalize_spec hi lo (by
    rw [I128.min_eq, hiValue]
    have := (abs_le.1 highDiff).1
    omega) (loValue.symm ▸ lowDiff)
  refine ⟨out, by simp [GridWide.subtract, hiRun, loLRun, loRRun, loRun, outRun], ?_⟩
  rw [outValue, hiValue, loValue, loLValue, loRValue]
  unfold gridWideValue
  ring

private theorem grid_negative_iff (a : GridWide) : a.high.val < 0 ↔ gridWideValue a < 0 := by
  have low := low_bound a.low
  unfold laneBase at low
  unfold gridWideValue laneBase
  norm_num at low ⊢
  omega

private theorem grid_zero_iff (a : GridWide) :
    a.high.val = 0 ∧ a.low.val = 0 ↔ gridWideValue a = 0 := by
  have low := low_bound a.low
  unfold laneBase at low
  unfold gridWideValue laneBase
  norm_num at low ⊢
  omega

theorem grid_negative_spec (a : GridWide) :
    GridWide.is_negative a = ok (decide (gridWideValue a < 0)) := by
  simp only [GridWide.is_negative, ok.injEq, decide_eq_decide, IScalar.lt_equiv]
  exact grid_negative_iff a

theorem grid_zero_spec (a : GridWide) :
    GridWide.is_zero a = ok (decide (gridWideValue a = 0)) := by
  by_cases h : a.high = 0#i128
  · simp [GridWide.is_zero, h, ← grid_zero_iff a, UScalar.eq_equiv]
  · have h' : a.high.val ≠ 0 := fun z => h (IScalar.eq_of_val_eq z)
    simp [GridWide.is_zero, h, ← grid_zero_iff a, h']

theorem grid_positive_spec (a : GridWide) :
    GridWide.is_positive a = ok (decide (0 < gridWideValue a)) := by
  have h := grid_negative_iff a
  have z := grid_zero_iff a
  by_cases hlt : (0#i128 : I128) < a.high
  · have h' : 0 < a.high.val := hlt
    have hp : 0 < gridWideValue a := by omega
    simp [GridWide.is_positive, hlt, hp]
  · have h' : ¬ 0 < a.high.val := hlt
    by_cases h0 : a.high = 0#i128
    · have hv : a.high.val = 0 := congrArg IScalar.val h0
      by_cases l0 : a.low = 0#u64
      · have zero := z.1 ⟨hv, congrArg UScalar.val l0⟩
        simp [GridWide.is_positive, h0, l0, zero]
      · have lv : a.low.val ≠ 0 := fun q => l0 (UScalar.eq_of_val_eq q)
        have positive : 0 < gridWideValue a := by simp [gridWideValue, hv, Nat.pos_of_ne_zero lv]
        simp [GridWide.is_positive, h0, l0, positive]
    · have hv : a.high.val ≠ 0 := fun q => h0 (IScalar.eq_of_val_eq q)
      have hn : ¬ 0 < gridWideValue a := (le_of_lt (h.1 (by omega))).not_gt
      simp [GridWide.is_positive, hlt, h0, hn]

/-- The nonnegative signed input splits into a quotient and an unsigned low lane. -/
theorem grid_from_nonnegative_spec (x : I128) (hx : 0 ≤ x.val) :
    ∃ out, GridWide.from_nonnegative x = ok out ∧ gridWideValue out = x.val := by
  obtain ⟨high, highRun, highValue⟩ := spec_imp_exists (div_by_base x)
  obtain ⟨rem, remRun, remValue⟩ := spec_imp_exists (rem_by_base x)
  have remBound := tmod_abs_lt x.val
  have remNonnegative : 0 ≤ rem.val := by
    rw [remValue, Int.tmod_eq_emod_of_nonneg hx]
    exact Int.emod_nonneg _ (by decide)
  obtain ⟨lo, loRun, loValue⟩ := spec_imp_exists (cast_to_u64 rem remNonnegative (by
    rw [remValue]; exact (abs_lt.1 remBound).2))
  refine ⟨⟨high, lo⟩, by simp [GridWide.from_nonnegative, highRun, remRun, loRun], ?_⟩
  rw [gridWideValue]
  dsimp
  rw [highValue, loValue, remValue, mul_comm, Int.mul_tdiv_add_tmod]

private abbrev wordBase : ℤ := 2 ^ 32

private theorem word_radix_value : WORD_RADIX.val = wordBase := by
  rw [WORD_RADIX]; rfl

private theorem word_div (x : I128) (hx : 0 ≤ x.val) :
    ∃ y, x / WORD_RADIX = ok y ∧ y.val = x.val / wordBase ∧ 0 ≤ y.val := by
  obtain ⟨y, run, val⟩ := spec_imp_exists (I128.div_spec
    (x := x) (y := WORD_RADIX) (by rw [word_radix_value]; decide)
    (fun h => by rw [word_radix_value] at h; exact (by decide : wordBase ≠ -1) h.2))
  rw [word_radix_value, Int.tdiv_eq_ediv_of_nonneg hx] at val
  exact ⟨y, run, val, by rw [val]; exact Int.ediv_nonneg hx (by decide)⟩

private theorem cast_to_u32 (x : I128) (hx : 0 ≤ x.val) (hTop : x.val < wordBase) :
    ∃ out : U32, lift (IScalar.hcast .U32 x) = ok out ∧ (out.val : ℤ) = x.val := by
  apply spec_imp_exists (IScalar.hcast_inBounds_spec .U32 x ⟨hx, ?_⟩)
  simp only [UScalar.max_UScalarTy_U32_eq, U32.max_eq, Nat.cast_ofNat]
  exact Int.le_sub_one_of_lt hTop

private theorem word_rem (x : I128) (hx : 0 ≤ x.val) :
    ∃ (y : I128) (out : U32), x % WORD_RADIX = ok y ∧
      lift (IScalar.hcast .U32 y) = ok out ∧ (out.val : ℤ) = x.val % wordBase := by
  obtain ⟨y, run, val⟩ := spec_imp_exists (I128.rem_spec x
    (y := WORD_RADIX) (by rw [word_radix_value]; decide))
  rw [word_radix_value, Int.tmod_eq_emod_of_nonneg hx] at val
  obtain ⟨out, bits, dec⟩ := cast_to_u32 y (by rw [val]; exact Int.emod_nonneg _ (by decide))
    (by rw [val]; exact Int.emod_lt_of_pos _ (by decide))
  exact ⟨y, out, run, bits, dec.trans val⟩

/-- A nonnegative two-lane value decodes to the same integer in the replay format. -/
theorem grid_word_spec (x : GridWide) (hx : 0 ≤ gridWideValue x) :
    ∃ out, GridWide.word x = ok out ∧ (wordValue out : ℤ) = gridWideValue x := by
  have highNonneg : 0 ≤ x.high.val := le_of_not_gt (fun h => (not_lt_of_ge hx) ((grid_negative_iff x).1 h))
  obtain ⟨low, lowRun, lowVal⟩ := spec_imp_exists (cast_u64 x.low)
  have lowNonneg : 0 ≤ low.val := by rw [lowVal]; positivity
  obtain ⟨high1, high1Run, high1Val, high1Nonneg⟩ := word_div x.high highNonneg
  obtain ⟨high2, high2Run, high2Val, high2Nonneg⟩ := word_div high1 high1Nonneg
  obtain ⟨high3, high3Run, high3Val, high3Nonneg⟩ := word_div high2 high2Nonneg
  obtain ⟨_, d0, d0Rem, d0Cast, d0Value⟩ := word_rem low lowNonneg
  obtain ⟨low1, low1Run, low1Val, low1Nonneg⟩ := word_div low lowNonneg
  have lowSmall : low.val < laneBase := lowVal.symm ▸ low_bound x.low
  have low1Small : low1.val < wordBase := by
    rw [low1Val, Int.ediv_lt_iff_lt_mul (by decide : 0 < wordBase)]
    exact lowSmall
  obtain ⟨d1, d1Cast, d1Value⟩ := cast_to_u32 low1 low1Nonneg low1Small
  obtain ⟨_, d2, d2Rem, d2Cast, d2Value⟩ := word_rem x.high highNonneg
  obtain ⟨_, d3, d3Rem, d3Cast, d3Value⟩ := word_rem high1 high1Nonneg
  obtain ⟨_, d4, d4Rem, d4Cast, d4Value⟩ := word_rem high2 high2Nonneg
  have high3Small : high3.val < wordBase := by
    rw [high3Val, Int.ediv_lt_iff_lt_mul (by decide : 0 < wordBase),
      high2Val, Int.ediv_lt_iff_lt_mul (by decide : 0 < wordBase),
      high1Val, Int.ediv_lt_iff_lt_mul (by decide : 0 < wordBase)]
    exact (abs_le.1 (abs128 x.high)).2.trans_lt (by decide)
  obtain ⟨d5, d5Cast, d5Value⟩ := cast_to_u32 high3 high3Nonneg high3Small
  let out : MaxRotationPolygonSource.rotation_polygon.words.PolygonWord :=
    ⟨Array.make 10#usize [d0,d1,d2,d3,d4,d5,0#u32,0#u32,0#u32,0#u32]⟩
  refine ⟨out, by simp [GridWide.word, lowRun, high1Run, high2Run, high3Run, d0Rem, d0Cast,
    low1Run, d1Cast, d2Rem, d2Cast, d3Rem, d3Cast, d4Rem, d4Cast, d5Cast, out], ?_⟩
  have lowExact : (d0.val : ℤ) + wordBase * d1.val = x.low.val := by
    rw [d0Value, d1Value, low1Val, Int.emod_add_mul_ediv, lowVal]
  have highExact : (d2.val : ℤ) + wordBase * (d3.val + wordBase * (d4.val + wordBase * d5.val)) =
      x.high.val := by
    rw [d5Value, high3Val, d4Value, Int.emod_add_mul_ediv, d3Value, high2Val, Int.emod_add_mul_ediv,
      d2Value, high1Val, Int.emod_add_mul_ediv]
  have hbase : wordBase * wordBase = laneBase := by decide
  change (↑(d0.val + RotationPolygonWords.radix * (d1.val + RotationPolygonWords.radix *
    (d2.val + RotationPolygonWords.radix * (d3.val + RotationPolygonWords.radix *
      (d4.val + RotationPolygonWords.radix * d5.val)))) : ℕ) : ℤ) = _
  push_cast
  change (d0.val : ℤ) + wordBase * (d1.val + wordBase *
    (d2.val + wordBase * (d3.val + wordBase * (d4.val + wordBase * d5.val)))) = _
  rw [mul_add, ← mul_assoc, ← add_assoc, lowExact, hbase, highExact, gridWideValue]
  ring

end Max.RotationPolygonCompileArithmetic

/-- info: 'Max.RotationPolygonCompileArithmetic.grid_product_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.grid_product_spec

/-- info: 'Max.RotationPolygonCompileArithmetic.grid_subtract_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.grid_subtract_spec

/-- info: 'Max.RotationPolygonCompileArithmetic.grid_word_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompileArithmetic.grid_word_spec
