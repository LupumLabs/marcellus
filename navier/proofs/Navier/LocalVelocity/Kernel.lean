import Navier.LocalVelocitySource.Funs
import Mathlib.Tactic.NormNum

/-! Exact word arithmetic for the Aeneas-translated local-velocity kernels. -/

open Aeneas Aeneas.Std Result WP
open NavierLocalVelocitySource.local_velocity_interval

namespace Navier.LocalVelocity

/-- Common denominator for the radius and for fixed-point current magnitudes. -/
def scale : ℕ := 50331648

theorem scale_word_value : LOCAL_VELOCITY_SCALE.val = scale := by
  unfold LOCAL_VELOCITY_SCALE scale
  rfl

private theorem extent_upper (radius : U32) : radius.val * scale < 2 ^ 58 := by
  have radiusUpper : radius.val < 2 ^ 32 := radius.hmax
  unfold scale
  omega

private theorem interval_endpoint_words (center : I64) (extent : U128)
    (extentSmall : extent.val < 2 ^ 58) :
    let wideCenter := core.convert.num.FromI128I64.from center
    let wideExtent := UScalar.hcast .I128 extent
    ∃ lower upper : I128,
      wideCenter - wideExtent = ok lower ∧ wideCenter + wideExtent = ok upper ∧
      lower.val = center.val - (extent.val : Int) ∧ upper.val = center.val + (extent.val : Int) := by
  dsimp only
  let wideCenter := core.convert.num.FromI128I64.from center
  let wideExtent := UScalar.hcast .I128 extent
  have centerValue : wideCenter.val = center.val := core.convert.num.FromI128I64.from_val_eq center
  have extentUpper : (extent.val : Int) < 2 ^ 58 := by exact_mod_cast extentSmall
  have extentFits : (extent.val : Int) ≤ IScalar.max .I128 := by
    rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  have extentValue : wideExtent.val = (extent.val : Int) := by
    simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 extent extentFits
  have centerLo : -(2 ^ 63 : Int) ≤ center.val := center.hmin
  have centerHi : center.val < 2 ^ 63 := center.hmax
  have widths : ∀ x : Int, -(2 ^ 64 : Int) ≤ x → x ≤ 2 ^ 64 →
      IScalar.min .I128 ≤ x ∧ x ≤ IScalar.max .I128 := by
    intro x lo hi
    rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq, IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  have subFits := widths (wideCenter.val - wideExtent.val) (by omega) (by omega)
  have addFits := widths (wideCenter.val + wideExtent.val) (by omega) (by omega)
  obtain ⟨lower, subCall, lowerValue⟩ := spec_imp_exists (IScalar.sub_spec subFits.1 subFits.2)
  obtain ⟨upper, addCall, upperValue⟩ := spec_imp_exists (IScalar.add_spec addFits.1 addFits.2)
  exact ⟨lower, upper, subCall, addCall, by simpa only [centerValue, extentValue] using lowerValue,
    by simpa only [centerValue, extentValue] using upperValue⟩

/-- The radius test returns normally for every input. Acceptance is equivalent to the
unbounded natural-number cap, and the signed endpoints are exact. -/
theorem interval_execution (center : I64) (primal dual : U128) (radius : U32) :
    ∃ result, check_local_velocity_interval center primal dual radius = ok result ∧
      match result with
      | none => (2 * (radius.val * scale)) ^ 2 < primal.val * dual.val
      | some bounds => primal.val * dual.val ≤ (2 * (radius.val * scale)) ^ 2 ∧
          bounds.lower.val = center.val - ((radius.val * scale : ℕ) : Int) ∧
          bounds.upper.val = center.val + ((radius.val * scale : ℕ) : Int) := by
  let wideRadius := core.convert.num.FromU128U32.from radius
  let wideScale := core.convert.num.FromU128U32.from LOCAL_VELOCITY_SCALE
  have radiusValue : wideRadius.val = radius.val := core.convert.num.FromU128U32.from_val_eq radius
  have scaleValue : wideScale.val = scale :=
    (core.convert.num.FromU128U32.from_val_eq _).trans scale_word_value
  have extentUpper := extent_upper radius
  have extentFits : wideRadius.val * wideScale.val ≤ UScalar.max .U128 := by
    rw [radiusValue, scaleValue, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  obtain ⟨extent, extentCall, extentValue⟩ := spec_imp_exists (UScalar.mul_spec extentFits)
  rw [radiusValue, scaleValue] at extentValue
  have twiceFits : (2#u128).val * extent.val ≤ UScalar.max .U128 := by
    rw [extentValue, UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    change 2 * (radius.val * scale) ≤ _
    omega
  obtain ⟨doubled, doubleCall, doubledValue⟩ := spec_imp_exists (UScalar.mul_spec twiceFits)
  rw [extentValue] at doubledValue
  change doubled.val = 2 * (radius.val * scale) at doubledValue
  have doubledUpper : doubled.val < 2 ^ 59 := by omega
  have squareFits : doubled.val * doubled.val ≤ UScalar.max .U128 := by
    have squareUpper := Nat.mul_lt_mul'' doubledUpper doubledUpper
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  obtain ⟨square, squareCall, squareValue⟩ := spec_imp_exists (UScalar.mul_spec squareFits)
  have squareExact : square.val = (2 * (radius.val * scale)) ^ 2 := by
    rw [squareValue, doubledValue, pow_two]
  obtain ⟨lower, upper, subCall, addCall, lowerValue, upperValue⟩ :=
    interval_endpoint_words center extent (extentValue ▸ extentUpper)
  rw [extentValue] at lowerValue upperValue
  unfold check_local_velocity_interval
  simp only [lift, bind_tc_ok, bne_iff_ne]
  rw [extentCall, bind_tc_ok, doubleCall, bind_tc_ok, squareCall, bind_tc_ok]
  by_cases zero : dual = 0#u128
  · rw [if_neg (fun h => h zero)]
    refine ⟨some ⟨lower, upper⟩, ?_, ?_, lowerValue, upperValue⟩
    · rw [subCall, bind_tc_ok, addCall, bind_tc_ok]
    · rw [zero]
      exact Nat.zero_le _
  · rw [if_pos zero]
    have dualNonzero : dual.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨quotient, divisionCall, quotientValue⟩ := UScalar.div_spec square dualNonzero
    rw [divisionCall, bind_tc_ok]
    have cap : primal.val ≤ quotient.val ↔ primal.val * dual.val ≤ square.val := by
      rw [quotientValue, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero dualNonzero)]
    by_cases rejected : quotient < primal
    · rw [if_pos rejected]
      refine ⟨none, rfl, ?_⟩
      rw [← squareExact]
      exact Nat.lt_of_not_ge fun h => (Nat.not_le_of_gt ((UScalar.lt_equiv _ _).mp rejected)) (cap.mpr h)
    · rw [if_neg rejected]
      refine ⟨some ⟨lower, upper⟩, ?_, ?_, lowerValue, upperValue⟩
      · rw [subCall, bind_tc_ok, addCall, bind_tc_ok]
      · rw [← squareExact]
        exact cap.mp (Nat.le_of_not_gt fun h => rejected ((UScalar.lt_equiv _ _).mpr h))

theorem interval_accepted (center : I64) (primal dual : U128) (radius : U32)
    (bounds : LocalVelocityBounds) (called : check_local_velocity_interval center primal dual radius =
      ok (some bounds)) :
    primal.val * dual.val ≤ (2 * (radius.val * scale)) ^ 2 ∧
      bounds.lower.val = center.val - ((radius.val * scale : ℕ) : Int) ∧
      bounds.upper.val = center.val + ((radius.val * scale : ℕ) : Int) := by
  obtain ⟨result, evaluated, meaning⟩ := interval_execution center primal dual radius
  have same := Result.ok.inj (evaluated.symm.trans called)
  subst result
  exact meaning

theorem interval_rejected (center : I64) (primal dual : U128) (radius : U32)
    (excess : (2 * (radius.val * scale)) ^ 2 < primal.val * dual.val) :
    check_local_velocity_interval center primal dual radius = ok none := by
  obtain ⟨result, evaluated, meaning⟩ := interval_execution center primal dual radius
  cases result with
  | none => exact evaluated
  | some bounds => exact (Nat.not_lt_of_ge meaning.1 excess).elim

/-- The separate zero-residual path returns the signed center at both endpoints. -/
theorem exact_interval_execution (center : I64) :
    ∃ bounds, exact_local_velocity_interval center = ok bounds ∧
      bounds.lower.val = center.val ∧ bounds.upper.val = center.val := by
  let wide := core.convert.num.FromI128I64.from center
  have value : wide.val = center.val := core.convert.num.FromI128I64.from_val_eq center
  exact ⟨⟨wide, wide⟩, rfl, value, value⟩

/-- The signed endpoint range shared by the two single-grid kernel paths. -/
def BoundsInRange (bounds : LocalVelocityBounds) : Prop :=
  (-(2 ^ 64 : Int) ≤ bounds.lower.val ∧ bounds.lower.val ≤ 2 ^ 64) ∧
  (-(2 ^ 64 : Int) ≤ bounds.upper.val ∧ bounds.upper.val ≤ 2 ^ 64)

private theorem bounds_in_range (center : I64) (bounds : LocalVelocityBounds) (extent : ℕ)
    (extentBound : extent < 2 ^ 58)
    (lower : bounds.lower.val = center.val - (extent : Int))
    (upper : bounds.upper.val = center.val + (extent : Int)) : BoundsInRange bounds := by
  have centerLo : -(2 ^ 63 : Int) ≤ center.val := center.hmin
  have centerHi : center.val < 2 ^ 63 := center.hmax
  have extentHi : (extent : Int) < 2 ^ 58 := by exact_mod_cast extentBound
  rw [BoundsInRange, lower, upper]
  omega

theorem accepted_endpoints_in_range (center : I64) (primal dual : U128) (radius : U32)
    (bounds : LocalVelocityBounds)
    (called : check_local_velocity_interval center primal dual radius = ok (some bounds)) :
    BoundsInRange bounds := by
  obtain ⟨_, lower, upper⟩ := interval_accepted center primal dual radius bounds called
  exact bounds_in_range center bounds _ (extent_upper radius) lower upper

theorem exact_endpoints_in_range (center : I64) (bounds : LocalVelocityBounds)
    (called : exact_local_velocity_interval center = ok bounds) : BoundsInRange bounds := by
  obtain ⟨result, ran, lower, upper⟩ := exact_interval_execution center
  have same := Result.ok.inj (ran.symm.trans called)
  subst result
  exact bounds_in_range center bounds 0 (by decide) (by simpa using lower) (by simpa using upper)

/-- Pair subtraction returns normally on either kind of reachable single-grid endpoint.
The lower endpoint subtracts the fine upper endpoint, and conversely. -/
theorem difference_execution (coarse fine : LocalVelocityBounds)
    (coarseFits : BoundsInRange coarse) (fineFits : BoundsInRange fine) :
    ∃ bounds, subtract_local_velocity_bounds coarse fine = ok bounds ∧
      bounds.lower.val = coarse.lower.val - fine.upper.val ∧
      bounds.upper.val = coarse.upper.val - fine.lower.val := by
  have sub_fits (a b : I128)
      (aFits : -(2 ^ 64 : Int) ≤ a.val ∧ a.val ≤ 2 ^ 64)
      (bFits : -(2 ^ 64 : Int) ≤ b.val ∧ b.val ≤ 2 ^ 64) :
      IScalar.min .I128 ≤ a.val - b.val ∧ a.val - b.val ≤ IScalar.max .I128 := by
    rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq, IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  have lowerFits := sub_fits coarse.lower fine.upper coarseFits.1 fineFits.2
  have upperFits := sub_fits coarse.upper fine.lower coarseFits.2 fineFits.1
  obtain ⟨lower, lowerCall, lowerValue⟩ := spec_imp_exists (IScalar.sub_spec lowerFits.1 lowerFits.2)
  obtain ⟨upper, upperCall, upperValue⟩ := spec_imp_exists (IScalar.sub_spec upperFits.1 upperFits.2)
  refine ⟨⟨lower, upper⟩, ?_, lowerValue, upperValue⟩
  unfold subtract_local_velocity_bounds
  rw [lowerCall, bind_tc_ok, upperCall, bind_tc_ok]

/-- Accepted edge arithmetic uses resistance `1/2` on a ground edge and `1` otherwise. -/
theorem edge_energy_execution (magnitude : U64) (ground : Bool) :
    ∃ result, current_energy_twice magnitude ground = ok result ∧
      match result with
      | none => ground = false ∧ UScalar.max .U128 < 2 * magnitude.val ^ 2
      | some word => word.val = if ground then magnitude.val ^ 2 else 2 * magnitude.val ^ 2 := by
  let wide := core.convert.num.FromU128U64.from magnitude
  have wideValue : wide.val = magnitude.val := core.convert.num.FromU128U64.from_val_eq magnitude
  have width : wide.val < 2 ^ 64 := by rw [wideValue]; exact magnitude.hmax
  have squareFits : wide.val * wide.val ≤ UScalar.max .U128 := by
    have squareUpper := Nat.mul_lt_mul'' width width
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  obtain ⟨square, squareCall, squareValue⟩ := spec_imp_exists (UScalar.mul_spec squareFits)
  rw [wideValue, ← pow_two] at squareValue
  unfold current_energy_twice
  simp only [lift, bind_tc_ok]
  rw [squareCall, bind_tc_ok]
  cases ground
  · simp only [Bool.false_eq_true, if_false]
    obtain ⟨limit, limitCall, limitValue⟩ :=
      UScalar.div_spec core.num.U128.MAX (y := 2#u128) (by decide)
    rw [limitCall, bind_tc_ok]
    have maxValue : core.num.U128.MAX.val = UScalar.max .U128 := by
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
      rfl
    have exactLimit : limit.val = UScalar.max .U128 / 2 := by rw [limitValue, maxValue]; rfl
    have cap : square.val ≤ limit.val ↔ 2 * square.val ≤ UScalar.max .U128 := by
      rw [exactLimit, Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.mul_comm square.val 2]
    by_cases accepted : square ≤ limit
    · rw [if_pos accepted]
      have fits : (2#u128).val * square.val ≤ UScalar.max .U128 :=
        cap.mp ((UScalar.le_equiv _ _).mp accepted)
      obtain ⟨word, call, value⟩ := spec_imp_exists (UScalar.mul_spec fits)
      rw [call, bind_tc_ok]
      refine ⟨some word, rfl, ?_⟩
      change word.val = 2 * magnitude.val ^ 2
      rw [value, squareValue]
      rfl
    · rw [if_neg accepted]
      refine ⟨none, rfl, True.intro, ?_⟩
      rw [← squareValue]
      exact Nat.lt_of_not_ge fun h => accepted ((UScalar.le_equiv _ _).mpr (cap.mpr h))
  · simp only [if_true]
    exact ⟨some square, rfl, squareValue⟩

theorem edge_energy_accepted (magnitude : U64) (ground : Bool) (word : U128)
    (called : current_energy_twice magnitude ground = ok (some word)) :
    word.val = if ground then magnitude.val ^ 2 else 2 * magnitude.val ^ 2 := by
  obtain ⟨result, evaluated, meaning⟩ := edge_energy_execution magnitude ground
  have same := Result.ok.inj (evaluated.symm.trans called)
  subst result
  exact meaning

end Navier.LocalVelocity
