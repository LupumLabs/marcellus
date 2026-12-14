import Max.Heat.EnclosureRounding
import Max.Heat.EnclosureSumExport

/-! Soundness of the production product, quotient, square/division, and checked
square-root exports on finite binary64 inputs. -/

namespace Max.EnclosureArithmetic

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxEnclosureArithmeticSource MaxEnclosureArithmeticSource.heat.enclosure
open core.option.Option.Insts.CoreOpsTry_traitTry (branch)
open core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible (from_residual)
open scoped max.binary64

set_option autoImplicit false

/-- Only a finite native multiplication or division result needs the nearest
property of IEEE binary64. Distance uses the exact real operation on the
decoded operands, also at subnormal and maximum-finite magnitudes. The
directional enclosure rejects a step to infinity. The square root need only
propose a word for the subsequent exact bracket check. -/
structure RoundsCorrectly (float : FloatOps) : Prop where
  mul : ∀ {left right : U64}, FiniteWord left → FiniteWord right →
    FiniteWord (float.mul left right) →
    Nearest (wordValue left * wordValue right) (float.mul left right)
  div : ∀ {numerator denominator : U64}, FiniteWord numerator → FiniteWord denominator →
    0 ≤ wordValue numerator → 0 < wordValue denominator →
    FiniteWord (float.div numerator denominator) →
    Nearest (wordValue numerator / wordValue denominator) (float.div numerator denominator)

private theorem compare_of_orders {α β : Type} [LinearOrder α] [LinearOrder β]
    {a b : α} {x y : β} (forward : a ≤ b ↔ x ≤ y) (backward : b ≤ a ↔ y ≤ x) :
    compare a b = compare x y := by
  simp only [LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq, lt_iff_le_not_ge,
    le_antisymm_iff, forward, backward]

private theorem swap_compare {α : Type} [LinearOrder α] (a b : α) :
    (compare a b).swap = compare b a :=
  ((compare_iff _ _).mpr (((compare_iff _ _).mp rfl).swap)).symm

private theorem magnitude_scaled (word : U64) :
    ((valueUnits word).natAbs : ℝ) = |wordValue word| * (2 : ℝ) ^ 1074 := by
  have scale : 0 < (2 : ℝ) ^ 1074 := by positivity
  rw [wordValue, abs_div, abs_of_pos scale, div_mul_cancel₀ _ scale.ne',
    Nat.cast_natAbs, Int.cast_abs]

set_option exponentiation.threshold 2048 in
private theorem product_compare_abs (left right target : U64) :
    product.compare_magnitudes left right target =
      ok (compare (|wordValue left| * |wordValue right|) |wordValue target|) := by
  unfold product.compare_magnitudes
  rw [Max.ProductOrder.compare_magnitudes_exact]
  apply congrArg ok
  let scale : ℝ := 2 ^ 1074
  have positive : 0 < scale := by dsimp [scale]; positivity
  have leftEq : (((valueUnits left).natAbs * (valueUnits right).natAbs : Nat) : ℝ) =
      |wordValue left| * |wordValue right| * scale ^ 2 := by
    rw [Nat.cast_mul, magnitude_scaled, magnitude_scaled]
    change (|wordValue left| * scale) * (|wordValue right| * scale) = _
    ring
  have rightEq : (((valueUnits target).natAbs * 2 ^ 1074 : Nat) : ℝ) =
      |wordValue target| * scale ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, magnitude_scaled]
    change |wordValue target| * scale * scale = _
    ring
  apply compare_of_orders <;>
    rw [← Nat.cast_le (α := ℝ), leftEq, rightEq,
      mul_le_mul_iff_of_pos_right (pow_pos positive _)]

private theorem ge_zero_true {word : U64} (finite : FiniteWord word)
    (nonneg : 0 ≤ wordValue word) : max.binary64.ge_zero word = ok true := by
  have notNaN : magnitudeCode word ≤ max.binary64.infCode := (show _ < _ from finite).le
  cases sign : isNegative word
  · simp [max.binary64.ge_zero, notNaN, sign]
  · have zero : magnitudeCode word = 0 := by
      by_contra notZero
      exact wordValue_nonzero notZero (le_antisymm (wordValue_nonpos_of_sign sign) nonneg)
    simp [max.binary64.ge_zero, sign, zero]

private theorem gt_zero_true {word : U64} (finite : FiniteWord word)
    (positive : 0 < wordValue word) : max.binary64.gt_zero word = ok true := by
  have notNaN : magnitudeCode word ≤ max.binary64.infCode := (show _ < _ from finite).le
  have nonzero : magnitudeCode word ≠ 0 := by
    intro zero
    have decoded := (valueUnits_zero_iff word).mpr zero
    simp [wordValue, decoded] at positive
  cases sign : isNegative word
  · simp [max.binary64.gt_zero, notNaN, sign, nonzero]
  · exact False.elim ((not_le_of_gt positive) (wordValue_nonpos_of_sign sign))

private theorem signed_product_direction (left right rounded : U64)
    (nearest : Nearest (wordValue left * wordValue right) rounded) :
    (if isNegative left != isNegative right
     then (compare (|wordValue left| * |wordValue right|) |wordValue rounded|).swap
     else compare (|wordValue left| * |wordValue right|) |wordValue rounded|) =
      compare (wordValue left * wordValue right) (wordValue rounded) := by
  have sameSign (nonneg : 0 ≤ wordValue left * wordValue right) :
      compare (|wordValue left| * |wordValue right|) |wordValue rounded| =
        compare (wordValue left * wordValue right) (wordValue rounded) := by
    rw [← abs_mul, abs_of_nonneg nonneg, abs_of_nonneg (nearest_nonneg nearest nonneg)]
  have differentSign (nonpos : wordValue left * wordValue right ≤ 0) :
      (compare (|wordValue left| * |wordValue right|) |wordValue rounded|).swap =
        compare (wordValue left * wordValue right) (wordValue rounded) := by
    rw [← abs_mul, abs_of_nonpos nonpos, abs_of_nonpos (nearest_nonpos nearest nonpos), swap_compare]
    exact compare_of_orders neg_le_neg_iff neg_le_neg_iff
  cases ls : isNegative left <;> cases rs : isNegative right
  · simpa using sameSign
      (mul_nonneg (wordValue_nonneg_of_sign ls) (wordValue_nonneg_of_sign rs))
  · simpa using differentSign
      (mul_nonpos_of_nonneg_of_nonpos (wordValue_nonneg_of_sign ls) (wordValue_nonpos_of_sign rs))
  · simpa using differentSign
      (mul_nonpos_of_nonpos_of_nonneg (wordValue_nonpos_of_sign ls) (wordValue_nonneg_of_sign rs))
  · simpa using sameSign
      (mul_nonneg_of_nonpos_of_nonpos (wordValue_nonpos_of_sign ls) (wordValue_nonpos_of_sign rs))

/-- The signed product uses the exact comparison of magnitudes and reverses
the order for opposite sign bits. Signed zero and a product below the minimum
subnormal use the same comparison. -/
theorem product_bounds_sound {float : FloatOps} (correct : RoundsCorrectly float)
    {left right : U64} {bounds : Bounds}
    (leftFinite : FiniteWord left) (rightFinite : FiniteWord right)
    (ran : product_bounds float left right = ok (some bounds)) :
    Contains bounds (wordValue left * wordValue right) := by
  by_cases finite : FiniteWord (float.mul left right)
  · have near := correct.mul leftFinite rightFinite finite
    have selection := signed_product_direction left right (float.mul left right) near
    apply directed_bounds_sound near
    simp only [product_bounds, max.binary64.mul, max.binary64.is_finite, finite,
      max.binary64.to_bits, max.binary64.is_sign_negative, product_compare_abs,
      bind_tc_ok, decide_true, if_true] at ran
    rw [← selection]
    split <;> rename_i signs <;> simpa [signs, max.binary64.reverse] using ran
  · simp [product_bounds, max.binary64.mul, max.binary64.is_finite, finite] at ran

private theorem quotient_direction (numerator denominator rounded : U64)
    (nonneg : 0 ≤ wordValue numerator) (positive : 0 < wordValue denominator)
    (nearest : Nearest (wordValue numerator / wordValue denominator) rounded) :
    (compare (|wordValue rounded| * |wordValue denominator|) |wordValue numerator|).swap =
      compare (wordValue numerator / wordValue denominator) (wordValue rounded) := by
  rw [abs_of_nonneg (nearest_nonneg nearest (div_nonneg nonneg positive.le)),
    abs_of_nonneg positive.le, abs_of_nonneg nonneg, swap_compare]
  exact compare_of_orders (div_le_iff₀ positive).symm (le_div_iff₀ positive).symm

/-- The positive quotient detects an underflowed low word and an inexact high
word using the product of its native rounded word and its denominator. -/
theorem quotient_bounds_sound {float : FloatOps} (correct : RoundsCorrectly float)
    {numerator denominator : U64} {bounds : Bounds}
    (numFinite : FiniteWord numerator) (denFinite : FiniteWord denominator)
    (nonnegative : 0 ≤ wordValue numerator) (positive : 0 < wordValue denominator)
    (ran : quotient_bounds float numerator denominator = ok (some bounds)) :
    Contains bounds (wordValue numerator / wordValue denominator) := by
  have numeratorCheck := ge_zero_true numFinite nonnegative
  have denominatorCheck := gt_zero_true denFinite positive
  by_cases finite : FiniteWord (float.div numerator denominator)
  · have near := correct.div numFinite denFinite nonnegative positive finite
    apply directed_bounds_sound near
    simpa only [quotient_bounds, numeratorCheck, denominatorCheck, max.binary64.div,
      max.binary64.is_finite, finite, max.binary64.to_bits, product_compare_abs, max.binary64.reverse,
      bind_tc_ok, decide_true, if_true, massert, quotient_direction _ _ _ nonnegative positive near] using ran
  · simp [quotient_bounds, numeratorCheck, denominatorCheck, max.binary64.div,
      max.binary64.is_finite, finite, massert] at ran

/-- The captured square-root helper validates both proposed endpoints with the
proved dyadic comparator. It is sound for every proposal of the native root
primitive that passes the check. -/
theorem sqrt_bounds_sound {float : FloatOps} {value : U64} {bounds : Bounds}
    (finite : FiniteWord value) (nonnegative : 0 ≤ wordValue value)
    (ran : sqrt_bounds float value = ok (some bounds)) :
    Contains bounds (Real.sqrt (wordValue value)) := by
  have finiteCheck : max.binary64.is_finite value = ok true := by
    simp [max.binary64.is_finite, finite]
  let direction := (compare (|wordValue (float.sqrt value)| * |wordValue (float.sqrt value)|)
    |wordValue value|).swap
  simp only [sqrt_bounds, finiteCheck, ge_zero_true finite nonnegative, max.binary64.sqrt,
    max.binary64.to_bits, product_compare_abs, max.binary64.reverse, bind_tc_ok, massert] at ran
  change (do
    let selected ← directed_bounds (float.sqrt value) direction
    let status ← branch selected
    match status with
    | .Continue val => do
      let accepted ← product.brackets_square_root val.lower val.upper value
      if accepted then ok (some val) else ok none
    | .Break residual => from_residual Bounds residual) = ok (some bounds) at ran
  cases endpoints : directed_bounds (float.sqrt value) direction with
  | div => simp [endpoints] at ran
  | fail error => simp [endpoints] at ran
  | ok optional =>
    cases optional with
    | none => simp [endpoints, branch, from_residual] at ran
    | some selected =>
      simp only [endpoints, branch, bind_tc_ok] at ran
      cases checked : product.brackets_square_root selected.lower selected.upper value with
      | div => simp [checked] at ran
      | fail error => simp [checked] at ran
      | ok accepted =>
        cases accepted with
        | false => simp [checked] at ran
        | true =>
          have same : selected = bounds := by simpa [checked] using ran
          subst selected
          have words := directed_bounds_finite endpoints
          have enclosure := Max.RootOrder.extracted_square_root_enclosure nonnegative checked
          exact ⟨words.1, words.2, enclosure.1, enclosure.2⟩

private theorem square_chain {first : Result (Option Bounds)} {second : U64 → Result (Option Bounds)}
    {upper : U64} (ran : (do
      let o ← first
      let cf ← branch o
      match cf with
      | .Continue val =>
        let o1 ← second val.upper
        let cf1 ← branch o1
        match cf1 with
        | .Continue val1 => ok (some val1.upper)
        | .Break residual => from_residual U64 residual
      | .Break residual => from_residual U64 residual) = ok (some upper)) :
    ∃ a b, first = ok (some a) ∧ second a.upper = ok (some b) ∧ b.upper = upper := by
  cases first with
  | div => simp at ran
  | fail error => simp at ran
  | ok someFirst =>
    cases someFirst with
    | none => simp [branch, from_residual] at ran
    | some a =>
      simp only [bind_tc_ok, branch] at ran
      cases stepped : second a.upper with
      | div => simp [stepped] at ran
      | fail error => simp [stepped] at ran
      | ok someSecond =>
        cases someSecond with
        | none => simp [stepped, from_residual] at ran
        | some b => exact ⟨a, b, rfl, stepped, by simpa [stepped, branch] using ran⟩

/-- Dividing first can enclose a representable quotient even when the
intermediate square cannot be exported. -/
theorem square_div_upper_by_quotient_sound {float : FloatOps} (correct : RoundsCorrectly float)
    {radius conductance upper : U64} (radiusFinite : FiniteWord radius)
    (conductanceFinite : FiniteWord conductance) (nonnegative : 0 ≤ wordValue radius)
    (positive : 0 < wordValue conductance)
    (ran : square_div_upper_by_quotient float radius conductance = ok (some upper)) :
    FiniteWord upper ∧ wordValue radius ^ 2 / wordValue conductance ≤ wordValue upper := by
  obtain ⟨a, b, divRan, mulRan, rfl⟩ :=
    square_chain (first := quotient_bounds float radius conductance)
      (second := fun endpoint => product_bounds float endpoint radius) ran
  have quotient := quotient_bounds_sound correct radiusFinite conductanceFinite nonnegative positive divRan
  have productBound := product_bounds_sound correct quotient.upperFinite radiusFinite mulRan
  refine ⟨productBound.upperFinite, ?_⟩
  calc
    wordValue radius ^ 2 / wordValue conductance =
        (wordValue radius / wordValue conductance) * wordValue radius := by ring
    _ ≤ wordValue a.upper * wordValue radius :=
      mul_le_mul_of_nonneg_right quotient.le_upper nonnegative
    _ ≤ wordValue b.upper := productBound.le_upper

/-- The fallback squares first, preserving an upper bound through underflow
of the intermediate square. -/
theorem square_div_upper_by_square_sound {float : FloatOps} (correct : RoundsCorrectly float)
    {radius conductance upper : U64} (radiusFinite : FiniteWord radius)
    (conductanceFinite : FiniteWord conductance) (positive : 0 < wordValue conductance)
    (ran : square_div_upper_by_square float radius conductance = ok (some upper)) :
    FiniteWord upper ∧ wordValue radius ^ 2 / wordValue conductance ≤ wordValue upper := by
  obtain ⟨a, b, mulRan, divRan, rfl⟩ :=
    square_chain (first := product_bounds float radius radius)
      (second := fun endpoint => quotient_bounds float endpoint conductance) ran
  have square := product_bounds_sound correct radiusFinite radiusFinite mulRan
  have nonneg : 0 ≤ wordValue a.upper := (mul_self_nonneg _).trans square.le_upper
  have quotient := quotient_bounds_sound correct square.upperFinite conductanceFinite nonneg positive divRan
  refine ⟨quotient.upperFinite, ?_⟩
  exact (div_le_div_of_nonneg_right (by simpa only [pow_two] using square.le_upper) positive.le).trans
    quotient.le_upper

/-- The captured dispatcher returns the dividing-first result when available
and otherwise uses the squaring-first result. Both successful paths are finite
upper bounds of the exact resistance energy. -/
theorem square_div_upper_sound {float : FloatOps} (correct : RoundsCorrectly float)
    {radius conductance upper : U64} (radiusFinite : FiniteWord radius)
    (conductanceFinite : FiniteWord conductance) (nonnegative : 0 ≤ wordValue radius)
    (positive : 0 < wordValue conductance)
    (ran : square_div_upper float radius conductance = ok (some upper)) :
    FiniteWord upper ∧ wordValue radius ^ 2 / wordValue conductance ≤ wordValue upper := by
  unfold square_div_upper at ran
  cases tried : square_div_upper_by_quotient float radius conductance with
  | div => simp [tried] at ran
  | fail error => simp [tried] at ran
  | ok optional =>
    cases optional with
    | none =>
      simp only [tried, bind_tc_ok] at ran
      exact square_div_upper_by_square_sound correct radiusFinite conductanceFinite positive ran
    | some candidate =>
      have same : candidate = upper := by simpa [tried] using ran
      subst candidate
      exact square_div_upper_by_quotient_sound correct radiusFinite conductanceFinite nonnegative positive tried

end Max.EnclosureArithmetic

/-- info: 'Max.EnclosureArithmetic.product_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.EnclosureArithmetic.product_bounds_sound

/-- info: 'Max.EnclosureArithmetic.quotient_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.EnclosureArithmetic.quotient_bounds_sound

/-- info: 'Max.EnclosureArithmetic.sqrt_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.EnclosureArithmetic.sqrt_bounds_sound

/-- info: 'Max.EnclosureArithmetic.square_div_upper_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.EnclosureArithmetic.square_div_upper_sound
