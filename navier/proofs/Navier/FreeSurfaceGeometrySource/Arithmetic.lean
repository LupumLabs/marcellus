import Navier.FreeSurfaceGeometrySource.Funs
import Mathlib.Tactic

/-! Integer meanings of the actual checked geometry leaves. Successful calls
are distinguished from capacity refusal; no floating or enclosure oracle occurs.
Cancellation and graph/ray interpretation are outside these arithmetic lemmas. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Arithmetic

open free_surface.geometry

abbrev Interval := fixed.Enclosure

def scale : ℝ := 281474976710656

theorem scale_pos : 0 < scale := by norm_num [scale]

def Contains (interval : Interval) (value : ℝ) : Prop :=
  (interval.lower.val : ℝ) ≤ value * scale ∧ value * scale ≤ interval.upper.val

theorem contains_ordered {interval : Interval} {value : ℝ}
    (inside : Contains interval value) : interval.lower.val ≤ interval.upper.val := by
  have ordered : (interval.lower.val : ℝ) ≤ interval.upper.val := le_trans inside.1 inside.2
  exact_mod_cast ordered

theorem checked_add_value {first second returned : I128}
    (called : I128.checked_add first second = some returned) :
    returned.val = first.val + second.val := by
  have specification := core.num.checked_add_IScalar_bv_spec first second
  have equation : core.num.checked_add_IScalar first second = some returned := called
  rw [equation] at specification
  exact specification.2.2.1

theorem checked_sub_value {first second returned : I128}
    (called : I128.checked_sub first second = some returned) :
    returned.val = first.val - second.val := by
  have specification := core.num.checked_sub_IScalar_bv_spec first second
  have equation : core.num.checked_sub_IScalar first second = some returned := called
  rw [equation] at specification
  exact specification.2.2.1

theorem checked_mul_value {first second returned : I128}
    (called : I128.checked_mul first second = some returned) :
    returned.val = first.val * second.val := by
  have specification := core.num.checked_mul_IScalar_bv_spec first second
  have equation : core.num.checked_mul_IScalar first second = some returned := called
  rw [equation] at specification
  exact specification.2.2.1

theorem checked_div_value {first second returned : I128}
    (called : I128.checked_div first second = some returned) :
    returned.val = Int.tdiv first.val second.val := by
  have specification := core.num.checked_div_IScalar_bv_spec first second
  have equation : core.num.checked_div_IScalar first second = some returned := called
  rw [equation] at specification
  exact specification.2.2.1

theorem checked_rem_value {first second returned : I128}
    (called : I128.checked_rem first second = some returned) :
    returned.val = Int.tmod first.val second.val := by
  have specification := core.num.checked_rem_IScalar_bv_spec first second
  have equation : core.num.checked_rem_IScalar first second = some returned := called
  rw [equation] at specification
  exact specification.2.1

theorem point_encloses (word : I128) :
    fixed.Enclosure.point word = ok { lower := word, upper := word } ∧
      Contains { lower := word, upper := word } ((word.val : ℝ) / scale) := by
  constructor
  · rfl
  · simp [Contains, (ne_of_gt scale_pos)]

theorem maximum_value (first second : I128) :
    ∃ returned, fixed.maximum first second = ok returned ∧
      returned.val = max first.val second.val := by
  unfold fixed.maximum
  split
  · refine ⟨second, rfl, ?_⟩
    have ordered : first.val < second.val := by scalar_tac
    exact (max_eq_right ordered.le).symm
  · refine ⟨first, rfl, ?_⟩
    have ordered : second.val ≤ first.val := by scalar_tac
    exact (max_eq_left ordered).symm

theorem minimum_value (first second : I128) :
    ∃ returned, core.cmp.Ord.min.trait_default core.cmp.OrdI128 first second = ok returned ∧
      returned.val = min first.val second.val := by
  by_cases ordered : first.val < second.val
  · refine ⟨first, ?_, (min_eq_left ordered.le).symm⟩
    simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default,
      core.cmp.Ord.min_body,
      core.cmp.impls.PartialOrdI128.lt, liftFun2, ordered]
  · refine ⟨second, ?_, (min_eq_right (le_of_not_gt ordered)).symm⟩
    simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default,
      core.cmp.Ord.min_body,
      core.cmp.impls.PartialOrdI128.lt, liftFun2, ordered]

theorem linear_between {a b x c lower upper : ℝ}
    (first : a ≤ x) (last : x ≤ b)
    (lowerA : lower ≤ a*c) (lowerB : lower ≤ b*c)
    (upperA : a*c ≤ upper) (upperB : b*c ≤ upper) :
    lower ≤ x*c ∧ x*c ≤ upper := by
  by_cases positive : 0 ≤ c
  · exact ⟨lowerA.trans (mul_le_mul_of_nonneg_right first positive),
      (mul_le_mul_of_nonneg_right last positive).trans upperB⟩
  · have negative : c ≤ 0 := le_of_not_ge positive
    exact ⟨lowerB.trans (mul_le_mul_of_nonpos_right last negative),
      (mul_le_mul_of_nonpos_right first negative).trans upperA⟩

theorem rectangle_between {a b c d x y lower upper : ℝ}
    (x0 : a ≤ x) (x1 : x ≤ b) (y0 : c ≤ y) (y1 : y ≤ d)
    (ac0 : lower ≤ a*c) (ad0 : lower ≤ a*d)
    (bc0 : lower ≤ b*c) (bd0 : lower ≤ b*d)
    (ac1 : a*c ≤ upper) (ad1 : a*d ≤ upper)
    (bc1 : b*c ≤ upper) (bd1 : b*d ≤ upper) :
    lower ≤ x*y ∧ x*y ≤ upper := by
  have first := linear_between (c := a) y0 y1
    (by simpa only [mul_comm] using ac0) (by simpa only [mul_comm] using ad0)
    (by simpa only [mul_comm] using ac1) (by simpa only [mul_comm] using ad1)
  have last := linear_between (c := b) y0 y1
    (by simpa only [mul_comm] using bc0) (by simpa only [mul_comm] using bd0)
    (by simpa only [mul_comm] using bc1) (by simpa only [mul_comm] using bd1)
  apply linear_between x0 x1
  · simpa only [mul_comm] using first.1
  · simpa only [mul_comm] using last.1
  · simpa only [mul_comm] using first.2
  · simpa only [mul_comm] using last.2

theorem add_encloses {first second returned : Interval} {x y : ℝ}
    (left : Contains first x) (right : Contains second y)
    (called : fixed.Enclosure.add first second = ok (.Ok returned)) :
    Contains returned (x+y) := by
  cases lowerCall : I128.checked_add first.lower second.lower with
  | none =>
    simp [fixed.Enclosure.add, fixed.checked, lift, lowerCall,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some lower =>
    cases upperCall : I128.checked_add first.upper second.upper with
    | none =>
      simp [fixed.Enclosure.add, fixed.checked, lift, lowerCall, upperCall,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | some upper =>
      simp [fixed.Enclosure.add, fixed.checked, lift, lowerCall, upperCall,
        core.result.Result.Insts.CoreOpsTry.branch] at called
      cases called
      have lowerValue := checked_add_value lowerCall
      have upperValue := checked_add_value upperCall
      unfold Contains at left right ⊢
      rw [lowerValue, upperValue]
      push_cast
      constructor <;> nlinarith [left.1, left.2, right.1, right.2]

theorem neg_encloses {interval returned : Interval} {value : ℝ}
    (inside : Contains interval value)
    (called : fixed.Enclosure.neg interval = ok (.Ok returned)) :
    Contains returned (-value) := by
  cases lowerCall : I128.checked_sub 0#i128 interval.upper with
  | none =>
    simp [fixed.Enclosure.neg, fixed.checked, lift, lowerCall,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some lower =>
    cases upperCall : I128.checked_sub 0#i128 interval.lower with
    | none =>
      simp [fixed.Enclosure.neg, fixed.checked, lift, lowerCall, upperCall,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | some upper =>
      simp [fixed.Enclosure.neg, fixed.checked, lift, lowerCall, upperCall,
        core.result.Result.Insts.CoreOpsTry.branch] at called
      cases called
      have lowerValue := checked_sub_value lowerCall
      have upperValue := checked_sub_value upperCall
      norm_num at lowerValue upperValue
      unfold Contains at inside ⊢
      rw [lowerValue, upperValue]
      push_cast
      constructor <;> nlinarith [inside.1, inside.2]

theorem sub_encloses {first second returned : Interval} {x y : ℝ}
    (left : Contains first x) (right : Contains second y)
    (called : fixed.Enclosure.sub first second = ok (.Ok returned)) :
    Contains returned (x-y) := by
  cases negativeCall : fixed.Enclosure.neg second with
  | fail error => simp [fixed.Enclosure.sub, negativeCall] at called
  | div => simp [fixed.Enclosure.sub, negativeCall] at called
  | ok result =>
    cases result with
    | Err error =>
      simp [fixed.Enclosure.sub, negativeCall,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | Ok negative =>
      have addition : fixed.Enclosure.add first negative = ok (.Ok returned) := by
        simpa [fixed.Enclosure.sub, negativeCall,
          core.result.Result.Insts.CoreOpsTry.branch] using called
      simpa only [sub_eq_add_neg] using add_encloses left (neg_encloses right negativeCall) addition

theorem truncation_floor_bounds (numerator denominator : ℤ) (positive : 0 < denominator) :
    let quotient := numerator.tdiv denominator
    let remainder := numerator.tmod denominator
    let floor := if remainder < 0 then quotient-1 else quotient
    floor*denominator ≤ numerator ∧ numerator < (floor+1)*denominator := by
  dsimp only
  have identity := Int.tdiv_mul_add_tmod numerator denominator
  have lower := Int.lt_tmod_of_pos numerator positive
  have upper := Int.tmod_lt_of_pos numerator positive
  split <;> constructor <;> nlinarith

theorem floor_bounds {numerator denominator returned : I128}
    (called : fixed.floor_div numerator denominator = ok (.Ok returned)) :
    0 < denominator.val ∧ returned.val * denominator.val ≤ numerator.val ∧
      numerator.val < (returned.val+1) * denominator.val := by
  by_cases nonpositive : denominator <= 0#i128
  · simp [fixed.floor_div, nonpositive] at called
  · have positive : 0 < denominator.val := by scalar_tac
    cases quotientCall : I128.checked_div numerator denominator with
    | none =>
      simp [fixed.floor_div, nonpositive, quotientCall, lift, fixed.checked,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | some quotient =>
      cases remainderCall : I128.checked_rem numerator denominator with
      | none =>
        simp [fixed.floor_div, nonpositive, quotientCall, remainderCall, lift, fixed.checked,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      | some remainder =>
        have quotientValue := checked_div_value quotientCall
        have remainderValue := checked_rem_value remainderCall
        have bounds := truncation_floor_bounds numerator.val denominator.val positive
        dsimp only at bounds
        rw [← quotientValue, ← remainderValue] at bounds
        by_cases negative : remainder < 0#i128
        · have negativeValue : remainder.val < 0 := by scalar_tac
          rw [if_pos negativeValue] at bounds
          cases subtractCall : I128.checked_sub quotient 1#i128 with
          | none =>
            simp [fixed.floor_div, nonpositive, quotientCall, remainderCall,
              negativeValue, subtractCall, lift, fixed.checked,
              core.result.Result.Insts.CoreOpsTry.branch] at called
          | some shifted =>
            simp [fixed.floor_div, nonpositive, quotientCall, remainderCall,
              negativeValue, subtractCall, lift, fixed.checked,
              core.result.Result.Insts.CoreOpsTry.branch] at called
            cases called
            have shiftedValue := checked_sub_value subtractCall
            exact ⟨positive, by simpa only [shiftedValue, show (1#i128).val = 1 from rfl] using bounds⟩
        · have nonnegativeValue : ¬remainder.val < 0 := by scalar_tac
          rw [if_neg nonnegativeValue] at bounds
          simp [fixed.floor_div, nonpositive, quotientCall, remainderCall,
            nonnegativeValue, lift, fixed.checked,
            core.result.Result.Insts.CoreOpsTry.branch] at called
          cases called
          exact ⟨positive, bounds⟩

theorem ceil_bounds {numerator denominator returned : I128}
    (called : fixed.ceil_div numerator denominator = ok (.Ok returned)) :
    0 < denominator.val ∧ numerator.val ≤ returned.val * denominator.val ∧
      (returned.val-1) * denominator.val < numerator.val := by
  cases negativeCall : I128.checked_sub 0#i128 numerator with
  | none =>
    simp [fixed.ceil_div, negativeCall, fixed.checked, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some negative =>
    cases floorCall : fixed.floor_div negative denominator with
    | fail error =>
      simp [fixed.ceil_div, negativeCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch, floorCall] at called
    | div =>
      simp [fixed.ceil_div, negativeCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch, floorCall] at called
    | ok result =>
      cases result with
      | Err error =>
        simp [fixed.ceil_div, negativeCall, fixed.checked, lift,
          core.result.Result.Insts.CoreOpsTry.branch, floorCall,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      | Ok floored =>
        cases returnCall : I128.checked_sub 0#i128 floored with
        | none =>
          simp [fixed.ceil_div, negativeCall, fixed.checked, lift,
            core.result.Result.Insts.CoreOpsTry.branch, floorCall, returnCall] at called
        | some ceiling =>
          simp [fixed.ceil_div, negativeCall, fixed.checked, lift,
            core.result.Result.Insts.CoreOpsTry.branch, floorCall, returnCall] at called
          cases called
          have negativeValue := checked_sub_value negativeCall
          have returnValue := checked_sub_value returnCall
          have bounds := floor_bounds floorCall
          refine ⟨bounds.1, ?_⟩
          norm_num at negativeValue returnValue
          constructor <;> nlinarith [bounds.2.1, bounds.2.2]

#print axioms point_encloses
#print axioms maximum_value
#print axioms add_encloses
#print axioms neg_encloses
#print axioms sub_encloses
#print axioms truncation_floor_bounds
#print axioms floor_bounds
#print axioms ceil_bounds

end Navier.FreeSurfaceGeometrySource.Arithmetic
