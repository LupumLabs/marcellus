import Navier.XPatchIntegralCapture.DirectedDivision

/-! The common signed count division, span clamp and final exact i64 casts. -/

open Aeneas Aeneas.Std Result WP NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.IntegralFinish

open cartesian.stokes3.stress.patch.weights (PatchWeight3 ceil)
open Navier.Grid3.XPatchPressure (StoredWeight)

set_option autoImplicit false

local notation "Q" => (2 : ℝ) ^ 48

/-- The identical arithmetic suffix in the full-turn and loop-terminal returns. -/
def finish (count : Usize) (lower upper bound : I128) : Result PatchWeight3 := do
  let divisor ← lift (UScalar.hcast .I128 count)
  let floored ← core.num.I128.div_euclid lower divisor
  let negative ← -. bound
  let clippedLo ← core.cmp.Ord.max.default core.cmp.OrdI128 floored negative
  let lowerWord ← lift (IScalar.cast .I64 clippedLo)
  let divisor ← lift (UScalar.hcast .I128 count)
  let ceiled ← ceil upper divisor
  let clippedHi ← NavierXPatchIntegralCapture.core.cmp.Ord.min.trait_default core.cmp.OrdI128 ceiled bound
  let upperWord ← lift (IScalar.cast .I64 clippedHi)
  ok ⟨lowerWord,upperWord⟩

private theorem max_call (a b : I128) :
    core.cmp.Ord.max.default core.cmp.OrdI128 a b = ok (if b.val < a.val then a else b) := by
  change (do let lower ← ok (decide (b.val < a.val)); ok (if lower then a else b)) = _
  by_cases lower : b.val < a.val <;> simp [lower]

private theorem min_call (a b : I128) :
    NavierXPatchIntegralCapture.core.cmp.Ord.min.trait_default core.cmp.OrdI128 a b = ok (if b.val < a.val then b else a) := by
  change (do let lower ← ok (decide (b.val < a.val)); ok (if lower then b else a)) = _
  by_cases lower : b.val < a.val <;> simp [lower]

private theorem cast_exact {a : I128} (lower : -1 ≤ (a.val : ℝ)/Q) (upper : (a.val : ℝ)/Q ≤ 1) :
    (IScalar.cast .I64 a).val = a.val := by
  have scale : 0 < Q := by positivity
  have low : -(2^48 : ℤ) ≤ a.val := by
    have := (le_div_iff₀ scale).1 lower
    rw [neg_one_mul] at this
    exact_mod_cast this
  have high : a.val ≤ (2^48 : ℤ) := by
    have := (div_le_iff₀ scale).1 upper
    rw [one_mul] at this
    exact_mod_cast this
  simpa only [lift,spec_ok] using IScalar.cast_inBounds_spec .I64 a (by scalar_tac)

/-- The common suffix returns an outward Q48 interval. The interval for the
    exact target permits the final word casts even when the raw sums are wider. -/
theorem finish_enclosed (count : Usize) (lower upper bound : I128) (target : ℝ)
    (positive : 0 < count.val)
    (loCap : -(2^118) ≤ lower.val ∧ lower.val ≤ 2^118)
    (hiCap : -(2^118) ≤ upper.val ∧ upper.val ≤ 2^118)
    (boundFits : 0 ≤ bound.val ∧ bound.val ≤ 2^48)
    (lo : ((lower.val : ℝ)/count.val)/Q ≤ target)
    (hi : target ≤ ((upper.val : ℝ)/count.val)/Q)
    (boundedTarget : -(bound.val : ℝ)/Q ≤ target ∧ target ≤ (bound.val : ℝ)/Q) :
    ∃ weight, finish count lower upper bound = ok weight ∧
      StoredWeight.contains ⟨weight.lower,weight.upper⟩ target := by
  let divisor : I128 := UScalar.hcast .I128 count
  have fits : (count.val : ℤ) ≤ IScalar.max .I128 := by
    have bound := count.hBounds
    cases System.Platform.numBits_eq <;> scalar_tac
  have divisorVal : divisor.val = count.val := by
    simpa only [divisor,lift,spec_ok] using UScalar.hcast_inBounds_spec .I128 count fits
  have positiveInt : 0 < divisor.val := by rw [divisorVal]; exact_mod_cast positive
  have divisorReal : (divisor.val : ℝ) = count.val := by exact_mod_cast divisorVal
  have enlarged : 2^118 ≤ 2^118*divisor.val := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ divisor.val by omega)
      (by norm_num : 0 ≤ (2:ℤ)^118)
  obtain ⟨floored,floorCall,_,_,floorEncl⟩ :=
    DirectedDivision.floor_returns lower divisor (2^118) positiveInt le_rfl (by omega) (by omega)
  obtain ⟨ceiled,ceilCall,_,ceilEncl⟩ :=
    DirectedDivision.ceil_returns upper divisor (2^118) positiveInt le_rfl hiCap (by omega) (by omega)
  obtain ⟨negative,negCall,negVal⟩ := DirectedDivision.negate_returns bound (by omega)
  have floorOut : (floored.val : ℝ)/Q ≤ target := by
    apply (div_le_div_of_nonneg_right floorEncl (by positivity : 0 ≤ Q)).trans
    rwa [divisorReal]
  have ceilOut : target ≤ (ceiled.val : ℝ)/Q := by
    refine hi.trans ?_
    rw [← divisorReal]
    exact div_le_div_of_nonneg_right ceilEncl (by positivity)
  let a : I128 := if negative.val < floored.val then floored else negative
  let b : I128 := if bound.val < ceiled.val then bound else ceiled
  have aVal : a.val = max floored.val negative.val := by
    unfold a
    split
    · rw [max_eq_left (le_of_lt ‹_›)]
    · rw [max_eq_right (le_of_not_gt ‹_›)]
  have bVal : b.val = min ceiled.val bound.val := by
    unfold b
    split
    · rw [min_eq_right (le_of_lt ‹_›)]
    · rw [min_eq_left (le_of_not_gt ‹_›)]
  let decode : ℤ → ℝ := fun n => (n : ℝ)/Q
  have mono : Monotone decode := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have lowerMeaning : (a.val : ℝ)/Q = max ((floored.val : ℝ)/Q) (-(bound.val : ℝ)/Q) := by
    change decode a.val = _
    rw [aVal, mono.map_max, negVal]
    simp only [decode,Int.cast_neg]
  have upperMeaning : (b.val : ℝ)/Q = min ((ceiled.val : ℝ)/Q) ((bound.val : ℝ)/Q) := by
    change decode b.val = _
    rw [bVal,mono.map_min]
  have loOut : (a.val : ℝ)/Q ≤ target := lowerMeaning.symm ▸ max_le floorOut boundedTarget.1
  have hiOut : target ≤ (b.val : ℝ)/Q := upperMeaning.symm ▸ le_min ceilOut boundedTarget.2
  have boundOne : (bound.val : ℝ)/Q ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < Q)).2
    rw [one_mul]
    exact_mod_cast boundFits.2
  have negBoundOne : -1 ≤ -(bound.val : ℝ)/Q := by rw [neg_div]; exact neg_le_neg boundOne
  have aLower : -(bound.val : ℝ)/Q ≤ (a.val : ℝ)/Q := by rw [lowerMeaning]; exact le_max_right _ _
  have bUpper : (b.val : ℝ)/Q ≤ (bound.val : ℝ)/Q := by rw [upperMeaning]; exact min_le_right _ _
  have aExact := cast_exact (negBoundOne.trans aLower) (loOut.trans (boundedTarget.2.trans boundOne))
  have bExact := cast_exact ((negBoundOne.trans boundedTarget.1).trans hiOut) (bUpper.trans boundOne)
  have lowerCall : core.cmp.Ord.max.default core.cmp.OrdI128 floored negative = ok a := max_call _ _
  have upperCall : NavierXPatchIntegralCapture.core.cmp.Ord.min.trait_default core.cmp.OrdI128 ceiled bound = ok b := min_call _ _
  refine ⟨⟨IScalar.cast .I64 a,IScalar.cast .I64 b⟩, ?_, ?_⟩
  · simp only [finish, lift, bind_tc_ok, ← show divisor = UScalar.hcast .I128 count from rfl,
      floorCall,negCall,lowerCall,ceilCall,upperCall]
  · change ((IScalar.cast .I64 a).val : ℝ)/Q ≤ target ∧ target ≤ ((IScalar.cast .I64 b).val : ℝ)/Q
    rw [aExact,bExact]
    exact ⟨loOut,hiOut⟩

end Navier.XPatchIntegralCapture.IntegralFinish

/-- info: 'Navier.XPatchIntegralCapture.IntegralFinish.finish_enclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralFinish.finish_enclosed
