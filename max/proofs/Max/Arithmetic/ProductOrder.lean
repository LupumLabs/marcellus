import Max.Generated.ProductOrderSource
import Max.Arithmetic.CompactBinary64
import Mathlib.Data.Nat.Log

/-! Exact magnitude order for the extracted binary64 product comparison. -/

namespace Max.ProductOrder

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open Max.CompactBinary64 (valueUnits)

private def shift (m : Nat) : Nat := 127 - Nat.log 2 m

private theorem shiftBound (m : Nat) : shift m ≤ 127 := Nat.sub_le ..

private theorem normalizedBand {m : Nat} (nonzero : m ≠ 0) (fits : m < 2 ^ 128) :
    2 ^ 127 ≤ m * 2 ^ shift m ∧ m * 2 ^ shift m < 2 ^ 128 := by
  have logFits : Nat.log 2 m < 128 :=
    (Nat.log_lt_iff_lt_pow (by decide) nonzero).mpr fits
  constructor
  · calc
      2 ^ 127 = (2 : Nat) ^ (Nat.log 2 m + shift m) := by congr 1; unfold shift; omega
      _ = 2 ^ Nat.log 2 m * 2 ^ shift m := Nat.pow_add ..
      _ ≤ m * 2 ^ shift m := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 nonzero)
  · calc
      m * 2 ^ shift m < 2 ^ (Nat.log 2 m + 1) * 2 ^ shift m :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) m) (Nat.pow_pos (by decide))
      _ = 2 ^ (Nat.log 2 m + 1 + shift m) := (Nat.pow_add ..).symm
      _ = 2 ^ 128 := by congr 1; unfold shift; omega

private theorem compareMul {a b k : Nat} (positive : 0 < k) :
    compare (a * k) (b * k) = compare a b := by
  rcases lt_trichotomy a b with lt | eq | gt
  · rw [Nat.compare_eq_lt.mpr lt, Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right lt positive)]
  · simp [eq]
  · rw [Nat.compare_eq_gt.mpr gt, Nat.compare_eq_gt.mpr (Nat.mul_lt_mul_of_pos_right gt positive)]

private theorem belowWhenLowerExponent {m n e f : Nat} (hm : m < 2 ^ 128) (hn : 2 ^ 127 ≤ n)
    (hef : e < f) : m * 2 ^ e < n * 2 ^ f := by
  calc
    m * 2 ^ e < 2 ^ 128 * 2 ^ e := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by decide))
    _ = 2 ^ (128 + e) := (Nat.pow_add ..).symm
    _ = 2 ^ (127 + (e + 1)) := by congr 1; omega
    _ = 2 ^ 127 * 2 ^ (e + 1) := Nat.pow_add ..
    _ ≤ 2 ^ 127 * 2 ^ f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ n * 2 ^ f := Nat.mul_le_mul_right _ hn

private theorem compareNormalized {m n e f : Nat}
    (hm : 2 ^ 127 ≤ m ∧ m < 2 ^ 128) (hn : 2 ^ 127 ≤ n ∧ n < 2 ^ 128) :
    (match compare e f with
      | .lt => .lt
      | .eq => compare m n
      | .gt => .gt) = compare (m * 2 ^ e) (n * 2 ^ f) := by
  rcases lt_trichotomy e f with lt | eq | gt
  · rw [Nat.compare_eq_lt.mpr lt, Nat.compare_eq_lt.mpr (belowWhenLowerExponent hm.2 hn.1 lt)]
  · subst f
    simp [compareMul (a := m) (b := n) (Nat.pow_pos (by decide) : 0 < (2 : Nat) ^ e)]
  · rw [Nat.compare_eq_gt.mpr gt, Nat.compare_eq_gt.mpr (belowWhenLowerExponent hn.2 hm.1 gt)]

private theorem scaleNormalization (m e : Nat) :
    (m * 2 ^ e) * 2 ^ 127 = (m * 2 ^ shift m) * 2 ^ (e + 127 - shift m) := by
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  congr 2
  have bound := shiftBound m
  omega

/-- The Rust normalization, with a common positive offset on its exponents. -/
private def compareDyads (m n e f : Nat) : Ordering :=
  if m = 0 ∨ n = 0 then compare m n else
    match compare (e + 127 - shift m) (f + 127 - shift n) with
    | .lt => .lt
    | .eq => compare (m * 2 ^ shift m) (n * 2 ^ shift n)
    | .gt => .gt

private theorem compareDyadsExact {m n e f : Nat} (hm : m < 2 ^ 128) (hn : n < 2 ^ 128) :
    compareDyads m n e f = compare (m * 2 ^ e) (n * 2 ^ f) := by
  unfold compareDyads
  by_cases hz : m = 0 ∨ n = 0
  · rw [if_pos hz]
    rcases hz with hz | hz
    · subst m
      by_cases hn : n = 0
      · simp [hn]
      · have hp : 0 < n * 2 ^ f := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pow_pos (by decide))
        rw [Nat.zero_mul, Nat.compare_eq_lt.mpr (Nat.pos_of_ne_zero hn), Nat.compare_eq_lt.mpr hp]
    · subst n
      by_cases hm : m = 0
      · simp [hm]
      · have hp : 0 < m * 2 ^ e := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pow_pos (by decide))
        rw [Nat.zero_mul, Nat.compare_eq_gt.mpr (Nat.pos_of_ne_zero hm), Nat.compare_eq_gt.mpr hp]
  · rw [if_neg hz]
    rw [compareNormalized (normalizedBand (fun h => hz (.inl h)) hm)
      (normalizedBand (fun h => hz (.inr h)) hn), ← scaleNormalization, ← scaleNormalization]
    exact compareMul (Nat.pow_pos (by decide))

private def exponentField (word : U64) : Nat := (word.val / 2 ^ 52) % 2 ^ 11
private def fraction (word : U64) : Nat := word.val % 2 ^ 52
private def significand (word : U64) : Nat :=
  if exponentField word = 0 then fraction word else 2 ^ 52 + fraction word
private def binaryExponent (word : U64) : Nat := exponentField word - 1

private theorem magnitudeUnits_parts (word : U64) :
    (valueUnits word).natAbs = significand word * 2 ^ binaryExponent word :=
  Max.CompactBinary64.natAbs_valueUnits_fields word

private theorem fieldFits (word : U64) : exponentField word < 2048 := Nat.mod_lt _ (by decide)
private theorem fractionFits (word : U64) : fraction word < 4503599627370496 := Nat.mod_lt _ (by decide)

private theorem significandFits (word : U64) : significand word < 2 ^ 53 := by
  unfold significand
  have fit := fractionFits word
  split <;> omega

private theorem exponentFits (word : U64) : binaryExponent word ≤ 2046 := by
  have fit := fieldFits word
  unfold binaryExponent
  omega

private def exponentWord (word : U64) : U32 :=
  UScalar.cast .U32 ((⟨word.bv >>> 52⟩ : U64) &&& 2047#u64)

private def fractionWord (word : U64) : U128 :=
  core.convert.num.FromU128U64.from (word &&& 4503599627370495#u64)

private theorem exponentWord_val (word : U64) : (exponentWord word).val = exponentField word := by
  unfold exponentWord
  rw [UScalar.cast_val_eq, UScalar.val_and]
  change ((word.bv >>> 52).toNat &&& (2 ^ 11 - 1)) % 2 ^ 32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (lt_trans (fieldFits word) (by decide))

private theorem fractionWord_val (word : U64) : (fractionWord word).val = fraction word := by
  unfold fractionWord
  rw [core.convert.num.FromU128U64.from_val_eq, UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod word.val 52

private theorem magnitude_parts_spec (word : U64) :
    MaxProductOrderSource.heat.enclosure.product.magnitude_parts word ⦃ p =>
      p.1.val = significand word ∧ p.2.val = binaryExponent word ⦄ := by
  have rightShift : (word >>> 52#i32 : Result U64) = ok ⟨word.bv >>> 52⟩ := rfl
  have fractionRadix : (1#u64 <<< 52#i32 : Result U64) = ok 4503599627370496#u64 := rfl
  have fractionMask : (4503599627370496#u64 - 1#u64 : Result U64) = ok 4503599627370495#u64 := rfl
  have significandRadix : (1#u128 <<< 52#i32 : Result U128) = ok 4503599627370496#u128 := rfl
  simp only [MaxProductOrderSource.heat.enclosure.product.magnitude_parts, rightShift, fractionRadix, fractionMask,
    significandRadix, lift, bind_tc_ok]
  change (if exponentWord word = 0#u32 then ok (fractionWord word, 0#u32)
    else do
      let m ← 4503599627370496#u128 + fractionWord word
      let e ← exponentWord word - 1#u32
      ok (m, e)) ⦃ p => p.1.val = significand word ∧ p.2.val = binaryExponent word ⦄
  have condition : exponentWord word = 0#u32 ↔ exponentField word = 0 := by
    rw [UScalar.eq_equiv, exponentWord_val]
    rfl
  by_cases fieldZero : exponentField word = 0
  · rw [if_pos (condition.mpr fieldZero), spec_ok]
    simp [significand, binaryExponent, fieldZero, fractionWord_val]
  · rw [if_neg (fun h => fieldZero (condition.mp h))]
    have smallFraction : (fractionWord word).val < 4503599627370496 := by
      rw [fractionWord_val]
      exact fractionFits word
    have positiveExponent : 0 < (exponentWord word).val := by
      rw [exponentWord_val]
      exact Nat.pos_of_ne_zero fieldZero
    step as ⟨m, hm⟩
    step as ⟨e, he, _⟩
    simp [hm, he, significand, binaryExponent, fieldZero, fractionWord_val, exponentWord_val]

private theorem leadingZeros_val (word : U128) (nonzero : word.val ≠ 0) :
    (core.num.U128.leading_zeros word).val = shift word.val := by
  have wordNonzero : word.bv ≠ 0 := by
    intro h
    exact nonzero (congrArg BitVec.toNat h)
  change (BitVec.ofNat 32 (BitVec.leadingZeros word.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros, if_neg wordNonzero]
  have fits : 128 - Nat.log 2 word.bv.toNat - 1 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt fits]
  change 128 - Nat.log 2 word.val - 1 = 127 - Nat.log 2 word.val
  omega

set_option exponentiation.threshold 2048 in
private theorem compare_magnitudes_spec (left right target : U64) :
    MaxProductOrderSource.heat.enclosure.product.compare_magnitudes left right target
      ⦃ result => result = compare ((valueUnits left).natAbs * (valueUnits right).natAbs)
        ((valueUnits target).natAbs * 2 ^ 1074) ⦄ := by
  obtain ⟨⟨lm, lp⟩, hLeft, hlm, hlp⟩ := spec_imp_exists (magnitude_parts_spec left)
  obtain ⟨⟨rm, rp⟩, hRight, hrm, hrp⟩ := spec_imp_exists (magnitude_parts_spec right)
  obtain ⟨⟨tm, tp⟩, hTarget, htm, htp⟩ := spec_imp_exists (magnitude_parts_spec target)
  have lExp : lp.val ≤ 2046 := by rw [hlp]; exact exponentFits left
  have rExp : rp.val ≤ 2046 := by rw [hrp]; exact exponentFits right
  have tExp : tp.val ≤ 2046 := by rw [htp]; exact exponentFits target
  have mulFits : lm.val * rm.val ≤ U128.max := by
    rw [hlm, hrm]
    refine le_trans (Nat.mul_le_mul (significandFits left).le (significandFits right).le) ?_
    rw [U128.max_eq]
    decide
  simp only [MaxProductOrderSource.heat.enclosure.product.compare_magnitudes,
    hLeft, hRight, hTarget, bind_tc_ok]
  step as ⟨product, hProduct⟩
  have productFits : product.val < 2 ^ 128 := U128.lt_succ_max product
  have targetFits : tm.val < 2 ^ 128 := U128.lt_succ_max tm
  have order := compareDyadsExact (e := lp.val + rp.val) (f := tp.val + 1074) productFits targetFits
  have units : compare (product.val * 2 ^ (lp.val + rp.val)) (tm.val * 2 ^ (tp.val + 1074)) =
      compare ((valueUnits left).natAbs * (valueUnits right).natAbs)
        ((valueUnits target).natAbs * 2 ^ 1074) := by
    rw [hProduct, hlm, hrm, htm, hlp, hrp, htp]
    simp only [magnitudeUnits_parts, Nat.pow_add]
    ac_rfl
  rw [← units, ← order]
  unfold compareDyads
  by_cases pZero : product.val = 0
  · have p0 : product = 0#u128 := UScalar.eq_of_val_eq pZero
    simp [p0]
  · have p0 : product ≠ 0#u128 := fun h => pZero (UScalar.val_eq_of_eq h)
    by_cases tZero : tm.val = 0
    · have t0 : tm = 0#u128 := UScalar.eq_of_val_eq tZero
      simp [p0, t0]
    · have t0 : tm ≠ 0#u128 := fun h => tZero (UScalar.val_eq_of_eq h)
      simp only [p0, t0, pZero, tZero, false_or, if_false, lift, bind_tc_ok]
      have productShift := leadingZeros_val product pZero
      have targetShift := leadingZeros_val tm tZero
      have productShiftFits : (core.num.U128.leading_zeros product).val ≤ 127 := by
        rw [productShift]
        exact shiftBound _
      have targetShiftFits : (core.num.U128.leading_zeros tm).val ≤ 127 := by
        rw [targetShift]
        exact shiftBound _
      step as ⟨eSum, eSumVal⟩
      step as ⟨eRaised, eRaisedVal⟩
      step as ⟨pPower, pPowerVal, _⟩
      step as ⟨tUnits, tUnitsVal⟩
      step as ⟨tRaised, tRaisedVal⟩
      step as ⟨tPower, tPowerVal, _⟩
      simp only [core.cmp.impls.OrdU32.cmp, pPowerVal, tPowerVal, eRaisedVal,
        eSumVal, tRaisedVal, tUnitsVal, productShift, targetShift]
      let productExponent := lp.val + rp.val + 127 - shift product.val
      let targetExponent := tp.val + 1074 + 127 - shift tm.val
      rcases lt_trichotomy productExponent targetExponent with lt | eq | gt
      · rw [Nat.compare_eq_lt.mpr lt]; rfl
      · rw [Nat.compare_eq_eq.mpr eq]
        have pBand := normalizedBand pZero productFits
        have tBand := normalizedBand tZero targetFits
        step as ⟨pn, hpn, _⟩
        step as ⟨tn, htn, _⟩
        simp only [core.cmp.impls.OrdU128.cmp, hpn, htn, productShift, targetShift, U128.size, U128.numBits,
          UScalarTy.U128_numBits_eq, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt pBand.2, Nat.mod_eq_of_lt tBand.2]
      · rw [Nat.compare_eq_gt.mpr gt]; rfl

/-- The extracted integer kernel compares the exact product and target magnitudes
in units of `2^-2148` for finite binary64 inputs. -/
theorem compare_magnitudes_exact (left right target : U64) :
    MaxProductOrderSource.heat.enclosure.product.compare_magnitudes left right target =
      ok (compare ((valueUnits left).natAbs * (valueUnits right).natAbs)
        ((valueUnits target).natAbs * 2 ^ 1074)) := by
  obtain ⟨_, ran, ordered⟩ := spec_imp_exists (compare_magnitudes_spec left right target)
  exact ran.trans (congrArg ok ordered)

open MaxProductOrderSource.heat.enclosure.product (compare_magnitudes)

/-- Negative zero behaves as zero. Half a subnormal lies strictly between the adjacent words. -/
theorem zero_and_subnormal_controls :
    compare_magnitudes 9223372036854775808#u64 4602678819172646912#u64 0#u64 = ok .eq ∧
    compare_magnitudes 1#u64 4602678819172646912#u64 0#u64 = ok .gt ∧
    compare_magnitudes 1#u64 4602678819172646912#u64 1#u64 = ok .lt :=
  ⟨rfl, rfl, rfl⟩

/-- The square of `1 + 2^-52` retains the term at `2^-104`. -/
theorem discarded_product_bit :
    compare_magnitudes 4607182418800017409#u64 4607182418800017409#u64 4607182418800017410#u64 =
      ok .gt := rfl

end Max.ProductOrder

/-- info: 'Max.ProductOrder.compare_magnitudes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ProductOrder.compare_magnitudes_exact
