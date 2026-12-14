import Max.Heat.EnclosureRounding
import Max.Arithmetic.Accumulator
import Max.Arithmetic.WordExpansion

/-! A total supplies the nearest binary64 word. The second emitted word, when
present, supplies the exact sign of its remainder. -/

namespace Max.EnclosureArithmetic

open Aeneas Aeneas.Std Result WP Max.CompactBinary64 Max.RootOrder
open Max.WideNearest (NearestEven overflowMidpoint)
open Max.WideMagnitude (limbValue)
open Max.SignedUpdate (storedValue)
open MaxEnclosureArithmeticSource MaxEnclosureArithmeticSource.heat.enclosure
open MaxWordExpansionSource.sum (WordExpansion)
open core.option.Option.Insts.CoreOpsTry_traitTry (branch)
open core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible (from_residual)
open scoped max.binary64

set_option autoImplicit false

private abbrev Limbs := Std.Array U64 34#usize
private abbrev nextBits := WordExpansion.next_bits

private def remainderDirection : Option U64 → Ordering
  | none => .eq
  | some word => if isNegative word then .lt else .gt

private def secondStep (first : Option U64) (rest : WordExpansion) : Result (Option U64) :=
  match first with
  | none => ok none
  | some _ => do
    let (word, _) ← nextBits rest
    ok word

private theorem exact_sum_call {state : sum.ExactSum} {rounded : U64}
    {expansion next : WordExpansion} {first remainder : Option U64}
    (total : sum.ExactSum.total state = ok (some rounded))
    (words : sum.ExactSum.words state = ok expansion)
    (step : nextBits expansion = ok (first, next))
    (rest : secondStep first next = ok remainder) :
    exact_sum_bounds state = directed_bounds rounded (remainderDirection remainder) := by
  simp only [exact_sum_bounds, total, branch, words, bind_tc_ok,
    sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next,
    Max.WordExpansion.iterator_next_execution, step]
  change (do
    let candidate ← secondStep first next
    let direction ← (match candidate with
      | none => ok Ordering.eq
      | some value => do
        let negative ← max.binary64.is_sign_negative value
        if negative then ok Ordering.lt else ok Ordering.gt)
    directed_bounds rounded direction) = _
  rw [rest, bind_tc_ok]
  cases remainder with
  | none => rfl
  | some word => cases sign : isNegative word <;>
      simp [remainderDirection, max.binary64.is_sign_negative, sign]

private theorem compare_units_sub (exact : Int) (rounded : U64) :
    compare (exact - valueUnits rounded) 0 = compare (unitsValue exact) (wordValue rounded) := by
  rw [← unitsValue_word]
  rcases lt_trichotomy exact (valueUnits rounded) with h | h | h
  · rw [compare_lt_iff_lt.mpr (sub_neg.mpr h), compare_lt_iff_lt.mpr (unitsValue_strictMono h)]
  · rw [h, sub_self]
    simp
  · rw [compare_gt_iff_gt.mpr (sub_pos.mpr h), compare_gt_iff_gt.mpr (unitsValue_strictMono h)]

private theorem residual_word_sign {word : U64} (nonzero : magnitudeCode word ≠ 0) :
    remainderDirection (some word) = compare (valueUnits word) 0 := by
  cases sign : isNegative word
  · have positive := (valueUnits_pos_iff word).mpr ⟨nonzero, sign⟩
    simp [remainderDirection, sign, compare_gt_iff_gt.mpr positive]
  · have negative := (valueUnits_neg_iff word).mpr ⟨nonzero, sign⟩
    simp [remainderDirection, sign, compare_lt_iff_lt.mpr negative]

private theorem rounded_residual_sign {exact : Int} {word : U64}
    (nonzero : magnitudeCode word ≠ 0) (nearest : NearestEven exact word) :
    remainderDirection (some word) = compare exact 0 := by
  rw [residual_word_sign nonzero]
  have closest := nearest.nearest 0#u64 (by decide)
  have zero : valueUnits 0#u64 = 0 := rfl
  rw [zero, sub_zero] at closest
  cases sign : isNegative word
  · have positive := (valueUnits_pos_iff word).mpr ⟨nonzero, sign⟩
    have exactPositive : 0 < exact := by
      by_contra! nonpositive
      rw [abs_of_nonpos nonpositive, abs_of_nonpos (by omega : exact - valueUnits word ≤ 0)]
        at closest
      omega
    rw [compare_gt_iff_gt.mpr positive, compare_gt_iff_gt.mpr exactPositive]
  · have negative := (valueUnits_neg_iff word).mpr ⟨nonzero, sign⟩
    have exactNegative : exact < 0 := by
      by_contra! nonnegative
      rw [abs_of_nonneg nonnegative, abs_of_nonneg (by omega : 0 ≤ exact - valueUnits word)]
        at closest
      omega
    rw [compare_lt_iff_lt.mpr negative, compare_lt_iff_lt.mpr exactNegative]

private theorem compact_export (high low : U64) {exact : Int}
    (valid : Max.FastTwoSum.ExactPair exact high low) :
    exact_sum_bounds (.Compact high low) = directed_bounds high (compare (unitsValue exact) (wordValue high)) := by
  have residual : exact - valueUnits high = valueUnits low := by
    have decoded := valid.decoded
    omega
  have total : sum.ExactSum.total (.Compact high low) = ok (some high) := rfl
  have words : sum.ExactSum.words (.Compact high low) = ok (.Compact high low) := rfl
  rw [← compare_units_sub, residual]
  by_cases highZero : magnitudeCode high = 0
  · have highValueZero := (valueUnits_zero_iff high).2 highZero
    have nearest := valid.nearest.nearest low valid.lowFinite
    rw [← valid.decoded, highValueZero, zero_add, sub_self, abs_zero] at nearest
    have lowValueZero : valueUnits low = 0 := by simpa [highValueZero] using nearest
    have lowZero := (valueUnits_zero_iff low).1 lowValueZero
    have ran := Max.WordExpansion.compact_next high low
    rw [if_neg (not_not_intro highZero), if_neg (not_not_intro lowZero)] at ran
    rw [lowValueZero]
    simpa [remainderDirection] using exact_sum_call total words ran
      (rfl : secondStep none (.Compact high low) = ok none)
  · have ran := Max.WordExpansion.compact_next high low
    rw [if_pos highZero] at ran
    have after := Max.WordExpansion.compact_next 0#u64 low
    rw [if_neg (by decide : ¬ magnitudeCode 0#u64 ≠ 0)] at after
    by_cases lowZero : magnitudeCode low = 0
    · rw [if_neg (not_not_intro lowZero)] at after
      have rest : secondStep (some high) (.Compact 0#u64 low) = ok none := by
        simp [secondStep, after]
      rw [(valueUnits_zero_iff low).2 lowZero]
      simpa [remainderDirection] using exact_sum_call total words ran rest
    · rw [if_pos lowZero] at after
      have rest : secondStep (some high) (.Compact 0#u64 low) = ok (some low) := by
        simp [secondStep, after]
      simpa only [residual_word_sign lowZero] using exact_sum_call total words ran rest

private theorem storedAbs (words : Slice U64) (negative : Bool) :
    (storedValue words negative).natAbs = limbValue words.val := by
  change (Max.WideNearest.signedUnits (limbValue words.val) negative).natAbs = _
  cases negative <;> simp [Max.WideNearest.signedUnits]

private theorem limbLength (words : Limbs) : words.to_slice.length = 34 := by
  rw [Array.length_to_slice]
  rfl

private theorem wide_uses_rounder {magnitude : Limbs} {negative : Bool} {rounded word : U64}
    {next : WordExpansion}
    (round : MaxWideRoundSource.sum.round_bits magnitude.to_slice negative = ok (some rounded))
    (step : nextBits (.Wide magnitude negative) = ok (some word, next)) :
    word = rounded := by
  have shift : (1#u64 <<< 63#i32 : Result U64) = ok 0x8000000000000000#u64 := rfl
  change MaxWordExpansionSource.sum.round_bits magnitude.to_slice negative = _ at round
  simp only [nextBits, WordExpansion.next_bits, lift, bind_tc_ok, round, shift, Array.to_slice_mut] at step
  split at step
  · simp at step
  · cases update : MaxWordExpansionSource.sum.add_value_bits magnitude.to_slice negative
        (rounded ^^^ 0x8000000000000000#u64) with
    | div => simp [update] at step
    | fail error => simp [update] at step
    | ok changed =>
      obtain ⟨status, limbs, sign⟩ := changed
      cases status with
      | none => simp [update] at step
      | some status =>
        have emitted := congrArg (fun (out : Result (Option U64 × WordExpansion)) => do
          let (value, _) ← out
          ok value) step
        simpa [update] using emitted.symm

private theorem wide_residual_step (magnitude : Limbs) (negative : Bool)
    (admitted : limbValue magnitude.val < overflowMidpoint) :
    ∃ word, (do
      let (r, _) ← nextBits (.Wide magnitude negative)
      ok r) = ok word ∧
      remainderDirection word = compare (storedValue magnitude.to_slice negative) 0 := by
  by_cases zero : limbValue magnitude.val = 0
  · have step := Max.WordExpansion.wide_next_zero magnitude negative zero
    have valZero : storedValue magnitude.to_slice negative = 0 := by
      apply Int.natAbs_eq_zero.mp
      rwa [storedAbs, Array.val_to_slice]
    exact ⟨none, by simp [step], by simp [remainderDirection, valZero]⟩
  · have positive := Nat.pos_of_ne_zero zero
    obtain ⟨word, _, _, step, _, nonzero, _, _⟩ :=
      Max.WordExpansion.wide_next magnitude negative positive admitted
    obtain ⟨rounded, round, _⟩ := spec_imp_exists
      (Max.WideRound.round_bits_execution magnitude.to_slice (limbLength magnitude) negative)
    cases rounded with
    | none =>
      have overflow := (Max.WideRound.round_bits_none_iff_overflow
        magnitude.to_slice (limbLength magnitude) negative).mp round
      rw [Array.val_to_slice] at overflow
      exact False.elim ((Nat.not_le_of_gt admitted) overflow)
    | some rounded =>
      have wordEq := wide_uses_rounder round step
      subst rounded
      have nearest := Max.WideRound.round_bits_nearest_even magnitude.to_slice (limbLength magnitude)
        negative word round
      exact ⟨some word, by simp [step], rounded_residual_sign nonzero nearest⟩

private theorem wide_export {wide : MaxAccumulatorSource.sum.Wide} {exact : Int} {rounded : U64}
    (size : wide.words.val.length = 34) (value : Max.Accumulator.wideValue wide = exact)
    (admitted : exact.natAbs < overflowMidpoint)
    (total : sum.ExactSum.total (.Wide wide) = ok (some rounded)) :
    exact_sum_bounds (.Wide wide) =
      directed_bounds rounded (compare (unitsValue exact) (wordValue rounded)) := by
  obtain ⟨magnitude, snapshot, copied⟩ := Max.WordExpansion.wide_snapshot ⟨wide.words, wide.negative⟩ size
  have words : sum.ExactSum.words (.Wide wide) = ok (.Wide magnitude wide.negative) := snapshot
  have snapshotValue : storedValue magnitude.to_slice wide.negative = exact := by
    rw [copied]
    exact value
  have snapshotAdmitted : limbValue magnitude.val < overflowMidpoint := by
    rwa [← Array.val_to_slice, ← storedAbs, snapshotValue]
  have round : MaxWideRoundSource.sum.round_bits magnitude.to_slice wide.negative = ok (some rounded) := by
    rw [copied]
    exact total
  rw [← compare_units_sub]
  by_cases zero : limbValue magnitude.val = 0
  · have step := Max.WordExpansion.wide_next_zero magnitude wide.negative zero
    have roundZero := Max.WideRound.round_bits_zero magnitude.to_slice wide.negative
      (by simpa only [Array.val_to_slice] using zero)
    have roundedZero : rounded = 0#u64 := by
      rw [roundZero] at round
      simpa using round.symm
    have exactZero : exact = 0 := by
      apply Int.natAbs_eq_zero.mp
      rwa [← snapshotValue, storedAbs, Array.val_to_slice]
    have zeroWord : valueUnits 0#u64 = 0 := rfl
    rw [exactZero, roundedZero, zeroWord, sub_zero]
    simpa [remainderDirection, roundedZero] using exact_sum_call total words step
      (rfl : secondStep none (.Wide magnitude wide.negative) = ok none)
  · obtain ⟨leading, rest, sign, stepped, _, _, remaining, smaller⟩ :=
      Max.WordExpansion.wide_next magnitude wide.negative (Nat.pos_of_ne_zero zero) snapshotAdmitted
    have same := wide_uses_rounder round stepped
    subst leading
    obtain ⟨word, restStep, direction⟩ := wide_residual_step rest sign (smaller.trans snapshotAdmitted)
    rw [remaining, snapshotValue] at direction
    rw [← direction]
    exact exact_sum_call total words stepped restStep

/-- The captured export uses the directed neighbors of the reported word,
with direction determined by comparing the represented exact total to it. -/
theorem exact_sum_export {state : sum.ExactSum} {exact : Int} {rounded : U64}
    (valid : Max.Accumulator.Represents exact state)
    (admitted : exact.natAbs < overflowMidpoint)
    (total : sum.ExactSum.total state = ok (some rounded)) :
    exact_sum_bounds state = directed_bounds rounded (compare (unitsValue exact) (wordValue rounded)) := by
  cases state with
  | Compact high low =>
    have roundedHigh : high = rounded := by
      change ok (some high) = ok (some rounded) at total
      simpa using total
    subst rounded
    exact compact_export high low valid
  | Wide wide => exact wide_export valid.1 valid.2 admitted total

/-- A successful native sum export encloses the exact accumulator in real
units. The compact and wide iterators both use the correct remainder sign,
including cancellation, nonzero subnormal remainders and midpoint ties. -/
theorem exact_sum_bounds_sound {state : sum.ExactSum} {exact : Int} {bounds : Bounds}
    (valid : Max.Accumulator.Represents exact state)
    (ran : exact_sum_bounds state = ok (some bounds)) :
    Contains bounds (unitsValue exact) := by
  obtain ⟨reported, total, report⟩ := Max.Accumulator.total_execution state valid
  change sum.ExactSum.total state = ok reported at total
  cases reported with
  | none => simp [exact_sum_bounds, total, branch, from_residual] at ran
  | some rounded =>
    rw [exact_sum_export valid report.1 total] at ran
    exact directed_bounds_sound (nearest_units report.2) ran

end Max.EnclosureArithmetic

/-- info: 'Max.EnclosureArithmetic.exact_sum_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.EnclosureArithmetic.exact_sum_bounds_sound
