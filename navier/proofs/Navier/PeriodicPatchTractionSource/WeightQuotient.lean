import Navier.PeriodicPatchTractionSource.Library
import Navier.PeriodicPatchTractionSource.SharedArithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The two directed divisions from the retained historical patch emission.
Only these declarations are carried over. -/

open Aeneas Aeneas.Std Result

namespace NavierPeriodicPatchTractionSource

/-- [navier::cartesian::stokes3::stress::patch::weights::ceil]:
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 55:0-57:1 -/
def cartesian.stokes3.stress.patch.weights.ceil
  (n : Std.I128) (d : Std.I128) : Result Std.I128 := do
  let i ← -. n
  let i1 ← core.num.I128.div_euclid i d
  -. i1

/-- [navier::cartesian::stokes3::stress::patch::weights::quotient]:
    Source: 'src/cartesian/stokes3/stress/patch/weights.rs', lines 58:0-61:1 -/
def cartesian.stokes3.stress.patch.weights.quotient
  (n : Std.I128) (lower_d : Std.I128) (upper_d : Std.I128) (upper : Bool) :
  Result Std.I128
  := do
  let d ← if (n >= 0#i128) = upper
          then ok lower_d
          else ok upper_d
  if upper
  then cartesian.stokes3.stress.patch.weights.ceil n d
  else core.num.I128.div_euclid n d

end NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.WeightQuotient

open NavierPeriodicPatchTractionSource
open cartesian.stokes3.stress.patch.weights (ceil quotient)

set_option autoImplicit false

private theorem signedNeg_successful (input out : I128) (actual : -. input = ok out) :
    out.val = -input.val := by
  have classified := IScalar.tryMk_eq .I128 (-input.val)
  change IScalar.tryMk .I128 (-input.val) = ok out at actual
  rw [actual] at classified
  exact classified.1

private theorem floor_bounds (n d : ℤ) (positive : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
      (n : ℝ) / (d : ℝ) < ((n / d : ℤ) : ℝ) + 1 := by
  have denominator : (0 : ℝ) < (d : ℝ) := by exact_mod_cast positive
  refine ⟨(le_div_iff₀ denominator).2 ?_, (div_lt_iff₀ denominator).2 ?_⟩
  · exact_mod_cast Int.ediv_mul_le n positive.ne'
  · have remainder := Int.emod_lt_of_pos n positive
    have divided := Int.emod_add_ediv_mul n d
    have bound : n < (n / d + 1) * d := by
      rw [add_mul, one_mul]
      linarith only [remainder, divided]
    exact_mod_cast bound

theorem ceil_successful (n d out : I128) (positive : 0 < d.val)
    (actual : ceil n d = ok out) :
    (n.val : ℝ) / (d.val : ℝ) ≤ (out.val : ℝ) ∧
      (out.val : ℝ) < (n.val : ℝ) / (d.val : ℝ) + 1 := by
  unfold ceil at actual
  obtain ⟨neg, negCall, next⟩ := SharedArithmetic.bind_success _ _ _ actual
  obtain ⟨floor, floorCall, outCall⟩ := SharedArithmetic.bind_success _ _ _ next
  have value := signedNeg_successful _ _ outCall
  have exactFloor := (Library.div_euclid_successful _ _ _ floorCall).2
  rw [signedNeg_successful _ _ negCall] at exactFloor
  obtain ⟨lower, upper⟩ := floor_bounds (-n.val) d.val positive
  rw [← exactFloor, Int.cast_neg, neg_div] at lower upper
  rw [value, Int.cast_neg]
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

private theorem div_mono_nonpositive {n lower upper : ℝ}
    (nonpositive : n ≤ 0) (positive : 0 < lower) (ordered : lower ≤ upper) :
    n / lower ≤ n / upper := by
  have move := div_le_div_of_nonneg_left (neg_nonneg.mpr nonpositive) positive ordered
  simpa only [neg_div, neg_neg] using neg_le_neg move

theorem quotient_successful (n lowerD upperD out : I128) (upper : Bool) (denominator : ℝ)
    (positive : 0 < lowerD.val) (lowerBound : (lowerD.val : ℝ) ≤ denominator)
    (upperBound : denominator ≤ (upperD.val : ℝ))
    (actual : quotient n lowerD upperD upper = ok out) :
    if upper then (n.val : ℝ) / denominator ≤ (out.val : ℝ)
    else (out.val : ℝ) ≤ (n.val : ℝ) / denominator := by
  have lowerPositive : 0 < (lowerD.val : ℝ) := by exact_mod_cast positive
  have denPositive := lowerPositive.trans_le lowerBound
  have upperPositive := denPositive.trans_le upperBound
  have upperIntPositive : 0 < upperD.val := by exact_mod_cast upperPositive
  have comparison : (0#i128 ≤ n) ↔ 0 ≤ n.val := by
    rw [IScalar.le_equiv]
    rfl
  unfold quotient at actual
  by_cases nonnegative : 0 ≤ n.val
  · have nonnegativeR : (0 : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast nonnegative
    have sign : 0#i128 ≤ n := comparison.mpr nonnegative
    cases upper
    · simp only [sign] at actual
      have exactFloor := (Library.div_euclid_successful _ _ _ actual).2
      exact (by rw [exactFloor]; exact (floor_bounds _ _ upperIntPositive).1 :
        (out.val : ℝ) ≤ (n.val : ℝ) / (upperD.val : ℝ)).trans
        (div_le_div_of_nonneg_left nonnegativeR denPositive upperBound)
    · simp only [sign, if_true, bind_tc_ok] at actual
      exact (div_le_div_of_nonneg_left nonnegativeR lowerPositive lowerBound).trans
        (ceil_successful _ _ _ positive actual).1
  · have nonpositiveR : (n.val : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge nonnegative)
    have sign : ¬ 0#i128 ≤ n := fun p => nonnegative (comparison.mp p)
    cases upper
    · simp only [sign] at actual
      have exactFloor := (Library.div_euclid_successful _ _ _ actual).2
      exact (by rw [exactFloor]; exact (floor_bounds _ _ positive).1 :
        (out.val : ℝ) ≤ (n.val : ℝ) / (lowerD.val : ℝ)).trans
        (div_mono_nonpositive nonpositiveR lowerPositive lowerBound)
    · simp only [sign, if_true] at actual
      exact (div_mono_nonpositive nonpositiveR denPositive upperBound).trans
        (ceil_successful _ _ _ upperIntPositive actual).1

end Navier.PeriodicPatchTractionSource.WeightQuotient

/-- info: 'Navier.PeriodicPatchTractionSource.WeightQuotient.ceil_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.WeightQuotient.ceil_successful

/-- info: 'Navier.PeriodicPatchTractionSource.WeightQuotient.quotient_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.WeightQuotient.quotient_successful
