import Navier.Stokes3PiPilot.PhaseContact

open Aeneas Aeneas.Std Result NavierStokes3PiPilot
open Aeneas.Std.WP
open Navier.FreeSurface.PhaseSource (arrayWord)

namespace Navier.Stokes3PiPilot

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row

private theorem zero_value : (0#i128).val = 0 := by decide
private theorem one_value : (1#i128).val = 1 := by decide

private theorem truncated_division (x d : Std.I128) (positive : 0 < d.val) :
    ∃ q r : Std.I128, x / d = ok q ∧ x % d = ok r ∧
      q.val = x.val.tdiv d.val ∧ r.val = x.val.tmod d.val := by
  obtain ⟨q, divided, quotient⟩ := IScalar.div_spec (x := x) (y := d)
    positive.ne' (by omega)
  obtain ⟨r, remainder, remainderValue⟩ :=
    spec_imp_exists (Std.I128.rem_spec x (y := d) positive.ne')
  exact ⟨q, r, divided, remainder, quotient, remainderValue⟩

/-- The actual emitted floor, with a correction only on a negative remainder. -/
theorem floor_div_total (x d : Std.I128) (positive : 0 < d.val) :
    ∃ out : Std.I128, kernel.floor_div x d = ok out ∧
      out.val * d.val ≤ x.val ∧ x.val < (out.val + 1) * d.val := by
  obtain ⟨q, r, divided, remainder, quotient, remainderValue⟩ :=
    truncated_division x d positive
  have identity : q.val * d.val + r.val = x.val := by
    rw [quotient, remainderValue]
    exact Int.tdiv_mul_add_tmod _ _
  by_cases negative : r.val < 0
  · have xNegative : x.val < 0 := by
      by_contra! xNonnegative
      exact (not_le_of_gt negative) (remainderValue ▸ Int.tmod_nonneg _ xNonnegative)
    have qNonpositive : q.val ≤ 0 := by
      rw [quotient]
      simpa only [Int.zero_tdiv] using (Int.tdiv_le_tdiv positive xNegative.le)
    have product : q.val * d.val ≤ q.val := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonpos_left (show 1 ≤ d.val by omega) qNonpositive)
    have lower : Std.I128.min ≤ q.val - (1#i128).val := by
      have xMin : Std.I128.min ≤ x.val := by scalar_tac
      rw [one_value]
      omega
    have upper : q.val - (1#i128).val ≤ Std.I128.max := by
      have qMax : q.val ≤ Std.I128.max := by scalar_tac
      rw [one_value]
      omega
    obtain ⟨out, corrected, value⟩ :=
      spec_imp_exists (Std.I128.sub_spec (x := q) (y := 1#i128) lower upper)
    have outValue : out.val = q.val - 1 := by simpa only [one_value] using value
    have remainderLower : -d.val < r.val := by
      rw [remainderValue]
      exact Int.lt_tmod_of_pos _ positive
    have branch : r < 0#i128 := by
      change r.val < (0#i128).val
      rwa [zero_value]
    refine ⟨out, by simp only [kernel.floor_div, divided, remainder, corrected, bind_tc_ok,
      if_pos branch], ?_, ?_⟩
    · rw [outValue, sub_mul, one_mul]
      omega
    · rw [outValue]
      simp only [sub_add_cancel]
      omega
  · have remainderUpper : r.val < d.val := by
      rw [remainderValue]
      exact Int.tmod_lt_of_pos _ positive
    have branch : ¬ r < 0#i128 := by
      change ¬ r.val < (0#i128).val
      rwa [zero_value]
    refine ⟨q, by simp only [kernel.floor_div, divided, remainder, bind_tc_ok, if_neg branch],
      by omega, ?_⟩
    rw [add_mul, one_mul]
    omega

/-- The actual emitted ceil, with a correction only on a positive remainder. -/
theorem ceil_div_total (x d : Std.I128) (positive : 0 < d.val) :
    ∃ out : Std.I128, kernel.ceil_div x d = ok out ∧
      (out.val - 1) * d.val < x.val ∧ x.val ≤ out.val * d.val := by
  obtain ⟨q, r, divided, remainder, quotient, remainderValue⟩ :=
    truncated_division x d positive
  have identity : q.val * d.val + r.val = x.val := by
    rw [quotient, remainderValue]
    exact Int.tdiv_mul_add_tmod _ _
  by_cases remainderPositive : 0 < r.val
  · have xPositive : 0 < x.val := by
      by_contra! xNonpositive
      have opposite := Int.tmod_nonneg d.val (by omega : 0 ≤ -x.val)
      rw [Int.neg_tmod, ← remainderValue] at opposite
      omega
    have qNonnegative : 0 ≤ q.val := by
      rw [quotient]
      exact Int.tdiv_nonneg xPositive.le positive.le
    have product : q.val ≤ q.val * d.val := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (show 1 ≤ d.val by omega) qNonnegative)
    have lower : Std.I128.min ≤ q.val + (1#i128).val := by
      have qMin : Std.I128.min ≤ q.val := by scalar_tac
      rw [one_value]
      omega
    have upper : q.val + (1#i128).val ≤ Std.I128.max := by
      have xMax : x.val ≤ Std.I128.max := by scalar_tac
      rw [one_value]
      omega
    obtain ⟨out, corrected, value⟩ :=
      spec_imp_exists (Std.I128.add_spec (x := q) (y := 1#i128) lower upper)
    have outValue : out.val = q.val + 1 := by simpa only [one_value] using value
    have remainderUpper : r.val < d.val := by
      rw [remainderValue]
      exact Int.tmod_lt_of_pos _ positive
    have branch : 0#i128 < r := by
      change (0#i128).val < r.val
      rwa [zero_value]
    refine ⟨out, by simp only [kernel.ceil_div, divided, remainder, corrected, bind_tc_ok,
      if_pos branch], ?_, ?_⟩
    · rw [outValue, add_sub_cancel_right]
      omega
    · rw [outValue, add_mul, one_mul]
      omega
  · have remainderLower : -d.val < r.val := by
      rw [remainderValue]
      exact Int.lt_tmod_of_pos _ positive
    have branch : ¬ 0#i128 < r := by
      change ¬ (0#i128).val < r.val
      rwa [zero_value]
    refine ⟨q, by simp only [kernel.ceil_div, divided, remainder, bind_tc_ok, if_neg branch],
      ?_, by omega⟩
    rw [sub_mul, one_mul]
    omega

/-- info: 'Navier.Stokes3PiPilot.floor_div_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_div_total

/-- info: 'Navier.Stokes3PiPilot.ceil_div_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceil_div_total

local notation "S" => (281474976710656 : ℤ)
local notation "L" => (398065729532860 : ℤ)

private theorem scale_call : kernel.ONE = ok (281474976710656#i128) := by
  rw [kernel.ONE, kernel.FRACTION]
  rfl

private theorem scale_value : (281474976710656#i128).val = S := by decide

private theorem root_choice (n : Std.I128) (upper : Bool) :
    ∃ d : Std.I128,
      (if (n ≥ 0#i128) = upper then ok ROOT_LO else ROOT_LO + 1#i128) = ok d ∧
      d.val = if (0 ≤ n.val) = upper then L else L + 1 := by
  have secondCall : ROOT_LO + 1#i128 = ok (398065729532861#i128) := by
    rw [ROOT_LO]
    rfl
  have rootValue : ROOT_LO.val = L := by rw [ROOT_LO]; decide
  have nextValue : (398065729532861#i128).val = L + 1 := by decide
  have same : (n ≥ 0#i128) = (0 ≤ n.val) := by
    change ((0#i128).val ≤ n.val) = (0 ≤ n.val)
    rw [zero_value]
  by_cases chooseLo : (0 ≤ n.val) = upper
  · exact ⟨ROOT_LO, by simp only [same, if_pos chooseLo], by rw [if_pos chooseLo, rootValue]⟩
  · exact ⟨398065729532861#i128, by simp only [same, if_neg chooseLo, secondCall],
      by rw [if_neg chooseLo, nextValue]⟩

private theorem scaled_endpoint (n : Std.I64) :
    ∃ z : Std.I128,
      core.convert.num.FromI128I64.from n * 281474976710656#i128 = ok z ∧
      z.val = n.val * S := by
  let wide := core.convert.num.FromI128I64.from n
  have low : -(2 : ℤ)^63 ≤ wide.val := by
    change -(2 : ℤ)^(IScalarTy.I64.numBits - 1) ≤ wide.val
    simpa only [wide, core.convert.num.FromI128I64.from_val_eq] using n.hmin
  have high : wide.val < (2 : ℤ)^63 := by
    change wide.val < (2 : ℤ)^(IScalarTy.I64.numBits - 1)
    simpa only [wide, core.convert.num.FromI128I64.from_val_eq] using n.hmax
  have left : Std.I128.min ≤ wide.val * (281474976710656#i128).val := by
    rw [scale_value, I128.min_eq]
    norm_num at low
    omega
  have right : wide.val * (281474976710656#i128).val ≤ Std.I128.max := by
    rw [scale_value, I128.max_eq]
    norm_num at high
    omega
  obtain ⟨z, multiplied, value⟩ :=
    spec_imp_exists (Std.I128.mul_spec (x := wide) (y := 281474976710656#i128) left right)
  refine ⟨z, multiplied, ?_⟩
  simpa only [wide, core.convert.num.FromI128I64.from_val_eq, scale_value] using value

private theorem i64_scale_bounds (n : Std.I64) :
    -(2 : ℤ)^111 ≤ n.val * S ∧ n.val * S ≤ 2^111 := by
  have low := n.hmin
  have high := n.hmax
  change -(2 : ℤ)^63 ≤ n.val at low
  change n.val < (2 : ℤ)^63 at high
  norm_num at low high ⊢
  omega

private theorem floor_room (out d : Std.I128) (positive : 0 < d.val) (z : ℤ)
    (zBounds : -(2 : ℤ)^111 ≤ z ∧ z ≤ 2^111)
    (low : out.val * d.val ≤ z) (high : z < (out.val + 1) * d.val) :
    -(2 : ℤ)^111 ≤ out.val ∧ out.val ≤ 2^111 := by
  have atLeastOne : 1 ≤ d.val := by omega
  constructor
  · by_contra! tooSmall
    have sign : out.val + 1 ≤ 0 := by omega
    have bound := mul_le_mul_of_nonpos_left atLeastOne sign
    rw [mul_one] at bound
    omega
  · by_contra! tooLarge
    have sign : 0 ≤ out.val := by omega
    have bound := mul_le_mul_of_nonneg_left atLeastOne sign
    rw [mul_one] at bound
    omega

private theorem ceil_room (out d : Std.I128) (positive : 0 < d.val) (z : ℤ)
    (zBounds : -(2 : ℤ)^111 ≤ z ∧ z ≤ 2^111)
    (low : (out.val - 1) * d.val < z) (high : z ≤ out.val * d.val) :
    -(2 : ℤ)^111 ≤ out.val ∧ out.val ≤ 2^111 := by
  have atLeastOne : 1 ≤ d.val := by omega
  constructor
  · by_contra! tooSmall
    have sign : out.val ≤ 0 := by omega
    have bound := mul_le_mul_of_nonpos_left atLeastOne sign
    rw [mul_one] at bound
    omega
  · by_contra! tooLarge
    have sign : 0 ≤ out.val - 1 := by omega
    have bound := mul_le_mul_of_nonneg_left atLeastOne sign
    rw [mul_one] at bound
    omega

private theorem normalize_lower (n : Std.I64) :
    ∃ (out : Std.I128) (d : ℤ),
      normalized.closure.Insts.CoreOpsFunctionFnPairI128BoolI128.call
        () (core.convert.num.FromI128I64.from n, false) = ok out ∧
      d = (if 0 ≤ n.val then L + 1 else L) ∧
      out.val * d ≤ n.val * S ∧ n.val * S < (out.val + 1) * d ∧
      -(2 : ℤ)^111 ≤ out.val ∧ out.val ≤ 2^111 := by
  let wide := core.convert.num.FromI128I64.from n
  obtain ⟨d, chosen, dValue⟩ := root_choice wide false
  have dMeaning : d.val = (if 0 ≤ n.val then L + 1 else L) := by
    rw [dValue, core.convert.num.FromI128I64.from_val_eq]
    split <;> simp_all
  have positive : 0 < d.val := by rw [dMeaning]; split <;> decide
  obtain ⟨z, multiplied, zValue⟩ := scaled_endpoint n
  obtain ⟨out, rounded, low, high⟩ := floor_div_total z d positive
  rw [zValue] at low high
  obtain ⟨roomLow, roomHigh⟩ := floor_room out d positive _ (i64_scale_bounds n) low high
  refine ⟨out, d.val, ?_, dMeaning, low, high, roomLow, roomHigh⟩
  simp only [normalized.closure.Insts.CoreOpsFunctionFnPairI128BoolI128.call, uncurry_apply_pair]
  rw [chosen]
  simp only [bind_tc_ok, Bool.false_eq_true, if_false, scale_call, multiplied, rounded]

private theorem normalize_upper (n : Std.I64) :
    ∃ (out : Std.I128) (d : ℤ),
      normalized.closure.Insts.CoreOpsFunctionFnPairI128BoolI128.call
        () (core.convert.num.FromI128I64.from n, true) = ok out ∧
      d = (if 0 ≤ n.val then L else L + 1) ∧
      (out.val - 1) * d < n.val * S ∧ n.val * S ≤ out.val * d ∧
      -(2 : ℤ)^111 ≤ out.val ∧ out.val ≤ 2^111 := by
  let wide := core.convert.num.FromI128I64.from n
  obtain ⟨d, chosen, dValue⟩ := root_choice wide true
  have dMeaning : d.val = (if 0 ≤ n.val then L else L + 1) := by
    rw [dValue, core.convert.num.FromI128I64.from_val_eq]
    split <;> simp_all
  have positive : 0 < d.val := by rw [dMeaning]; split <;> decide
  obtain ⟨z, multiplied, zValue⟩ := scaled_endpoint n
  obtain ⟨out, rounded, low, high⟩ := ceil_div_total z d positive
  rw [zValue] at low high
  obtain ⟨roomLow, roomHigh⟩ := ceil_room out d positive _ (i64_scale_bounds n) low high
  refine ⟨out, d.val, ?_, dMeaning, low, high, roomLow, roomHigh⟩
  have chosen' : (if (wide ≥ 0#i128) = True then ok ROOT_LO else ROOT_LO + 1#i128) = ok d := by
    simpa only [eq_self] using chosen
  simp only [normalized.closure.Insts.CoreOpsFunctionFnPairI128BoolI128.call, uncurry_apply_pair]
  rw [chosen']
  simp only [bind_tc_ok, if_true, scale_call, multiplied, rounded]

private theorem clip_lower (a b : Std.I128) :
    NavierStokes3PiPilot.core.cmp.Ord.max.default core.cmp.OrdI128 a b =
      ok (core.cmp.impls.OrdI128.max a b) := by
  simp [NavierStokes3PiPilot.core.cmp.Ord.max.default, Aeneas.Std.core.cmp.Ord.max.default,
    Aeneas.Std.core.cmp.Ord.max_body, core.cmp.impls.PartialOrdI128.lt,
    core.cmp.impls.OrdI128.max]
  split_ifs <;> rfl

private theorem clip_upper (a b : Std.I128) :
    core.cmp.Ord.min.trait_default core.cmp.OrdI128 a b =
      ok (core.cmp.impls.OrdI128.min a b) := by
  simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body,
    core.cmp.impls.PartialOrdI128.lt, core.cmp.impls.OrdI128.min]
  split_ifs <;> rfl

/-- The emitted normalization returns the clipped, padded floor and ceiling.
The intermediate inequalities characterize the exact integer roundings. -/
theorem normalized_words (input : free_surface.phase.Q48Interval) :
    let lowerDivisor := if 0 ≤ input.lower.val then L + 1 else L
    let upperDivisor := if 0 ≤ input.upper.val then L else L + 1
    ∃ (out : Array Std.I128 2#usize) (floor ceil : ℤ),
      normalized input = ok out ∧
      floor * lowerDivisor ≤ input.lower.val * S ∧
      input.lower.val * S < (floor + 1) * lowerDivisor ∧
      (ceil - 1) * upperDivisor < input.upper.val * S ∧
      input.upper.val * S ≤ ceil * upperDivisor ∧
      (arrayWord out 0).val = max (floor - 1) (-S) ∧
      (arrayWord out 1).val = min (ceil + 1) S := by
  dsimp only
  obtain ⟨floor, dl, lowerCall, dlValue, lowerRound, lowerStrict, floorMin, floorMax⟩ :=
    normalize_lower input.lower
  obtain ⟨ceil, du, upperCall, duValue, upperStrict, upperRound, ceilMin, ceilMax⟩ :=
    normalize_upper input.upper
  have floorRoom : Std.I128.min ≤ floor.val - (1#i128).val ∧
      floor.val - (1#i128).val ≤ Std.I128.max := by
    rw [one_value, I128.min_eq, I128.max_eq]
    norm_num at floorMin floorMax
    omega
  have ceilRoom : Std.I128.min ≤ ceil.val + (1#i128).val ∧
      ceil.val + (1#i128).val ≤ Std.I128.max := by
    rw [one_value, I128.min_eq, I128.max_eq]
    norm_num at ceilMin ceilMax
    omega
  obtain ⟨lower, lowerPadded, lowerPaddedValue⟩ :=
    spec_imp_exists (Std.I128.sub_spec (x := floor) (y := 1#i128) floorRoom.1 floorRoom.2)
  obtain ⟨upper, upperPadded, upperPaddedValue⟩ :=
    spec_imp_exists (Std.I128.add_spec (x := ceil) (y := 1#i128) ceilRoom.1 ceilRoom.2)
  have notMin : (281474976710656#i128).val ≠ IScalar.min .I128 := by scalar_tac
  obtain ⟨minusOne, minusOneCall, minusOneValue⟩ :=
    spec_imp_exists (HNeg.hNeg.step (281474976710656#i128) notMin)
  let clippedLower := core.cmp.impls.OrdI128.max lower minusOne
  let clippedUpper := core.cmp.impls.OrdI128.min upper (281474976710656#i128)
  rw [dlValue] at lowerStrict
  rw [duValue] at upperStrict
  refine ⟨Array.make 2#usize [clippedLower, clippedUpper], floor.val, ceil.val, ?_, ?_,
    lowerStrict, upperStrict, ?_, ?_, ?_⟩
  · simp only [normalized, free_surface.phase.Q48Interval.lower_q48,
      free_surface.phase.Q48Interval.upper_q48, lift, bind_tc_ok, lowerCall, upperCall,
      lowerPadded, upperPadded, scale_call, minusOneCall, clip_lower, clip_upper, clippedLower, clippedUpper]
  · simpa only [dlValue] using lowerRound
  · simpa only [duValue] using upperRound
  · change clippedLower.val = _
    simp only [clippedLower, core.cmp.impls.OrdI128.max_val, lowerPaddedValue,
      minusOneValue, one_value, scale_value]
  · change clippedUpper.val = _
    simp only [clippedUpper, core.cmp.impls.OrdI128.min_val, upperPaddedValue,
      one_value, scale_value]

/-- info: 'Navier.Stokes3PiPilot.normalized_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_words

local notation "T" => (281474976710656 : ℝ)
local notation "R" => (Real.sqrt 2 * T)

private theorem scale_positive : 0 < T := by norm_num

private theorem root_bounds : (L : ℝ) < R ∧ R < ((L + 1 : ℤ) : ℝ) := by
  obtain ⟨low, high⟩ := Navier.Semantics.FreeSurfacePhaseTaylor.sqrt_two_q48_bounds
  change 398065729532860 / T < Real.sqrt 2 at low
  change Real.sqrt 2 < 398065729532861 / T at high
  constructor
  · exact (div_lt_iff₀ scale_positive).mp low
  · have bound := (lt_div_iff₀ scale_positive).mp high
    norm_num at bound ⊢
    exact bound

private theorem selected_lower (z : ℤ) :
    let d := if 0 ≤ z then L + 1 else L
    (z : ℝ) / (d : ℝ) ≤ (z : ℝ) / R := by
  have rPositive : 0 < R := by
    have lower := root_bounds.1
    norm_num at lower
    linarith
  dsimp only
  by_cases positive : 0 ≤ z
  · rw [if_pos positive]
    apply (div_le_div_iff₀ (by norm_num : 0 < ((L + 1 : ℤ) : ℝ)) rPositive).2
    have sign : 0 ≤ (z : ℝ) := by exact_mod_cast positive
    exact mul_le_mul_of_nonneg_left root_bounds.2.le sign
  · rw [if_neg positive]
    apply (div_le_div_iff₀ (by norm_num : 0 < (L : ℝ)) rPositive).2
    have sign : (z : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge positive)
    exact mul_le_mul_of_nonpos_left root_bounds.1.le sign

private theorem selected_upper (z : ℤ) :
    let d := if 0 ≤ z then L else L + 1
    (z : ℝ) / R ≤ (z : ℝ) / (d : ℝ) := by
  have rPositive : 0 < R := by
    have lower := root_bounds.1
    norm_num at lower
    linarith
  dsimp only
  by_cases positive : 0 ≤ z
  · rw [if_pos positive]
    apply (div_le_div_iff₀ rPositive (by norm_num : 0 < (L : ℝ))).2
    have sign : 0 ≤ (z : ℝ) := by exact_mod_cast positive
    exact mul_le_mul_of_nonneg_left root_bounds.1.le sign
  · rw [if_neg positive]
    apply (div_le_div_iff₀ rPositive (by norm_num : 0 < ((L + 1 : ℤ) : ℝ))).2
    have sign : (z : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge positive)
    exact mul_le_mul_of_nonpos_left root_bounds.2.le sign

private theorem normalize_round_bounds (input : free_surface.phase.Q48Interval)
    (floor ceil : ℤ) (represented : ℝ)
    (contains : Contains input (Real.sqrt 2 * represented))
    (low : floor * (if 0 ≤ input.lower.val then L + 1 else L) ≤ input.lower.val * S)
    (high : input.upper.val * S ≤ ceil * (if 0 ≤ input.upper.val then L else L + 1)) :
    (floor : ℝ) / T ≤ represented ∧ represented ≤ (ceil : ℝ) / T := by
  let dl : ℤ := if 0 ≤ input.lower.val then L + 1 else L
  let du : ℤ := if 0 ≤ input.upper.val then L else L + 1
  have dlPositive : 0 < (dl : ℝ) := by dsimp only [dl]; split <;> norm_num
  have duPositive : 0 < (du : ℝ) := by dsimp only [du]; split <;> norm_num
  have sqrtPositive : 0 < Real.sqrt (2 : ℝ) := by positivity
  have rPositive : 0 < R := mul_pos sqrtPositive scale_positive
  change floor * dl ≤ input.lower.val * S at low
  change input.upper.val * S ≤ ceil * du at high
  have lowValue : (floor : ℝ) * (dl : ℝ) ≤ (input.lower.val : ℝ) * T := by exact_mod_cast low
  have highValue : (input.upper.val : ℝ) * T ≤ (ceil : ℝ) * (du : ℝ) := by exact_mod_cast high
  obtain ⟨containsLower, containsUpper⟩ := contains
  rw [show (2 : ℝ)^48 = T by norm_num] at containsLower containsUpper
  have lowPhase : (input.lower.val : ℝ) / R ≤ represented := by
    apply (div_le_iff₀ rPositive).2
    have enclosed := (div_le_iff₀ scale_positive).mp containsLower
    calc
      _ ≤ (Real.sqrt 2 * represented) * T := enclosed
      _ = _ := by ring
  have highPhase : represented ≤ (input.upper.val : ℝ) / R := by
    apply (le_div_iff₀ rPositive).2
    have enclosed := (le_div_iff₀ scale_positive).mp containsUpper
    calc
      _ = (Real.sqrt 2 * represented) * T := by ring
      _ ≤ _ := enclosed
  exact ⟨((div_le_div_iff₀ scale_positive dlPositive).2 lowValue).trans
    ((selected_lower input.lower.val).trans lowPhase),
    highPhase.trans ((selected_upper input.upper.val).trans
      ((div_le_div_iff₀ duPositive scale_positive).2 highValue))⟩

/-- An enclosure using the exact machine words returned by the row. -/
def Q48Contains (interval : Array Std.I128 2#usize) (value : ℝ) : Prop :=
  ((arrayWord interval 0).val : ℝ) / T ≤ value ∧
    value ≤ ((arrayWord interval 1).val : ℝ) / T

/-- The emitted normalization encloses the exact value when the phase interval
covers its scaled approximation within one Q48 unit. -/
theorem normalized_encloses (input : free_surface.phase.Q48Interval) (represented exactValue : ℝ)
    (contains : Contains input (Real.sqrt 2 * represented))
    (near : |exactValue - represented| ≤ 1 / T) (range : |exactValue| ≤ 1) :
    ∃ out, normalized input = ok out ∧ Q48Contains out exactValue := by
  obtain ⟨out, floor, ceil, called, low, _, _, high, clippedLower, clippedUpper⟩ :=
    normalized_words input
  obtain ⟨lower, upper⟩ := normalize_round_bounds input floor ceil represented contains low high
  have ⟨shiftLow, shiftHigh⟩ := abs_le.mp near
  have ⟨rangeLow, rangeHigh⟩ := abs_le.mp range
  have paddedLower : ((floor - 1 : ℤ) : ℝ) / T ≤ exactValue := by
    push_cast
    rw [sub_div]
    linarith
  have paddedUpper : exactValue ≤ ((ceil + 1 : ℤ) : ℝ) / T := by
    push_cast
    rw [add_div]
    linarith
  refine ⟨out, called, ?_, ?_⟩
  · rw [clippedLower]
    apply (div_le_iff₀ scale_positive).2
    rw [Int.cast_max, max_le_iff]
    exact ⟨(div_le_iff₀ scale_positive).mp paddedLower, by
      have bounded := mul_le_mul_of_nonneg_right rangeLow scale_positive.le
      norm_num at bounded ⊢
      exact bounded⟩
  · rw [clippedUpper]
    apply (le_div_iff₀ scale_positive).2
    rw [Int.cast_min, le_min_iff]
    exact ⟨(le_div_iff₀ scale_positive).mp paddedUpper, by
      have bounded := mul_le_mul_of_nonneg_right rangeHigh scale_positive.le
      norm_num at bounded ⊢
      exact bounded⟩

/-- info: 'Navier.Stokes3PiPilot.normalized_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_encloses

/-- At the emitted word, both rows of the actual phase return enclose the
cosine and sine of the exact rational turn. -/
theorem phase_of_encloses (n : Std.I64) (span : cartesian.stokes3.stress.patch.TurnSpan3)
    (word : Std.U64) (positive : 0 < span.denominator.val) :
    let m := n.val.natAbs * span.numerator.val
    let d := 2 * span.denominator.val
    let exactAngle := 2 * Real.pi * ((m : ℝ) / d)
    word.val = (m % d) * 2^64 / d →
    ∃ out, phase_of word = ok out ∧
      Q48Contains (arrayWord out 0) (Real.cos exactAngle) ∧
      Q48Contains (arrayWord out 1) (Real.sin exactAngle) := by
  dsimp only
  intro floor
  let exactAngle := 2 * Real.pi * ((↑(n.val.natAbs * span.numerator.val) : ℝ) /
    ↑(2 * span.denominator.val))
  obtain ⟨pair, phaseCall, containsCos, containsSin⟩ := phase_of_qualified word
  obtain ⟨cosShift, sinShift⟩ := sinc_phase_displacement n span word positive floor
  obtain ⟨cosine, normalizedCos, cosineBounds⟩ :=
    normalized_encloses pair.cosine (Real.cos (wordAngle word)) (Real.cos exactAngle)
      containsCos (by simpa only [show (2 : ℝ)^48 = T by norm_num] using cosShift.le)
      (Real.abs_cos_le_one exactAngle)
  obtain ⟨sine, normalizedSin, sineBounds⟩ :=
    normalized_encloses pair.sine (Real.sin (wordAngle word)) (Real.sin exactAngle)
      containsSin (by simpa only [show (2 : ℝ)^48 = T by norm_num] using sinShift.le)
      (Real.abs_sin_le_one exactAngle)
  refine ⟨Array.make 2#usize [cosine, sine], ?_, cosineBounds, sineBounds⟩
  simp only [phaseCall, normalizedCos, normalizedSin, bind_tc_ok]

/-- info: 'Navier.Stokes3PiPilot.phase_of_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_of_encloses

/-- On the noninteger branch, the actual sinc quotient receives a successful
phase return whose two rows enclose the exact rational-turn components. -/
theorem sinc_fixed_phase_encloses (n : Std.I64)
    (span : cartesian.stokes3.stress.patch.TurnSpan3) (pi : Array Std.I128 2#usize)
    (nonzero : n ≠ 0#i64) (positive : 0 < span.denominator.val)
    (noninteger : (n.val.natAbs * span.numerator.val) % span.denominator.val ≠ 0) :
    let m := n.val.natAbs * span.numerator.val
    let d := 2 * span.denominator.val
    let exactAngle := 2 * Real.pi * ((m : ℝ) / d)
    let p := core.convert.num.FromU64U32.from span.numerator
    let q := core.convert.num.FromU64U32.from span.denominator
    ∃ (wideSize : Std.I128) (word : Std.U64) (phase : Array (Array Std.I128 2#usize) 2#usize),
      wideSize.val = (n.val.natAbs : ℤ) ∧ word.val = (m % d) * 2^64 / d ∧
      phase_of word = ok phase ∧ sinc_fixed n span pi = sinc_tail wideSize p q pi phase ∧
      Q48Contains (arrayWord phase 0) (Real.cos exactAngle) ∧
      Q48Contains (arrayWord phase 1) (Real.sin exactAngle) := by
  obtain ⟨wideSize, word, wideSizeValue, floor, sincCall⟩ :=
    sinc_fixed_noninteger_word n span pi nonzero positive noninteger
  obtain ⟨phase, phaseCall, cosine, sine⟩ := phase_of_encloses n span word positive floor
  exact ⟨wideSize, word, phase, wideSizeValue, floor, phaseCall,
    by simp only [sincCall, phaseCall, bind_tc_ok], cosine, sine⟩

/-- info: 'Navier.Stokes3PiPilot.sinc_fixed_phase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_fixed_phase_encloses

end Navier.Stokes3PiPilot
