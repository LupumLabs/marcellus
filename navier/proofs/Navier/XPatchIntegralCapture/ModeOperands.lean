import Navier.XPatchIntegralCapture.Funs
import Navier.Grid3.XPatchIntegralWeights

/-! Exact bounded words for the two emitted sine-difference divisions. -/

open Aeneas Aeneas.Std Result WP NavierXPatchIntegralCapture
open core.convert.num

namespace Navier.XPatchIntegralCapture.ModeOperands

open cartesian.stokes3.stress.patch.weights (SCALE PI_LO)

set_option autoImplicit false

local notation "scaleWord" => 281474976710656#i128
local notation "piUpper" => 884279719003556#i128

private theorem word_sine_difference (last first : I64) :
    -(2 ^ 64) ≤ last.val - first.val ∧ last.val - first.val ≤ 2 ^ 64 := by
  have a := last.hBounds
  have b := first.hBounds
  change -(2 ^ 63) ≤ last.val ∧ last.val < 2 ^ 63 at a
  change -(2 ^ 63) ≤ first.val ∧ first.val < 2 ^ 63 at b
  omega

/-- The emitted sign order is `last.lower - first.upper` below and
    `last.upper - first.lower` above. This operates on either original pair. -/
theorem numerator_returns (last first : I64) :
    SCALE = ok scaleWord ∧
    ∃ gap scaled : I128,
      (FromI128I64.from last - FromI128I64.from first) = ok gap ∧
      gap * scaleWord = ok scaled ∧ scaled.val = (last.val - first.val) * 2 ^ 48 ∧
      -(2 ^ 112) ≤ scaled.val ∧ scaled.val ≤ 2 ^ 112 := by
  have scaleCall : SCALE = ok scaleWord := by with_unfolding_all rfl
  have ⟨left,right⟩ := word_sine_difference last first
  have fitsLow : I128.min ≤ (FromI128I64.from last).val - (FromI128I64.from first).val := by
    rw [FromI128I64.from_val_eq, FromI128I64.from_val_eq]
    exact (by norm_num [I128.min, I128.numBits] : I128.min ≤ -(2 ^ 64)).trans left
  have fitsHigh : (FromI128I64.from last).val - (FromI128I64.from first).val ≤ I128.max := by
    rw [FromI128I64.from_val_eq, FromI128I64.from_val_eq]
    exact right.trans (by norm_num [I128.max, I128.numBits])
  obtain ⟨gap, subtraction, gapValue⟩ := spec_imp_exists (I128.sub_spec fitsLow fitsHigh)
  rw [FromI128I64.from_val_eq, FromI128I64.from_val_eq] at gapValue
  have low : -(2 ^ 112) ≤ gap.val * (scaleWord).val := by
    rw [gapValue, show (scaleWord).val = 2 ^ 48 by decide]
    norm_num at left ⊢
    omega
  have high : gap.val * (scaleWord).val ≤ 2 ^ 112 := by
    rw [gapValue, show (scaleWord).val = 2 ^ 48 by decide]
    norm_num at right ⊢
    omega
  obtain ⟨scaled, multiplication, scaledValue⟩ := spec_imp_exists
    (I128.mul_spec (x := gap) (y := scaleWord)
      ((by norm_num [I128.min,I128.numBits] : I128.min ≤ -(2 ^ 112)).trans low)
      (high.trans (by norm_num [I128.max,I128.numBits])))
  refine ⟨scaleCall,gap,scaled,subtraction,multiplication,?_,scaledValue.symm ▸ low,scaledValue.symm ▸ high⟩
  rw [scaledValue, gapValue, show (scaleWord).val = 2 ^ 48 by decide]

/-- Both literal-directed products fit i128 throughout the admitted band. -/
theorem divisor_words_return (m : Usize) (small : m.val ≤ 2 ^ 52) :
    (UScalar.hcast .I128 m).val = (m.val : ℤ) ∧ PI_LO + 1#i128 = ok piUpper ∧
    ∃ low high : I128,
      PI_LO * UScalar.hcast .I128 m = ok low ∧ piUpper * UScalar.hcast .I128 m = ok high ∧
      low.val = 884279719003555 * (m.val : ℤ) ∧ high.val = 884279719003556 * (m.val : ℤ) := by
  have smallInt : (m.val : ℤ) ≤ 2 ^ 52 := by exact_mod_cast small
  have nonnegative : 0 ≤ (m.val : ℤ) := Int.natCast_nonneg _
  have castFit : (m.val : ℤ) ≤ IScalar.max .I128 := by scalar_tac
  have exactCast : (UScalar.hcast .I128 m).val = (m.val : ℤ) := by
    simpa only [lift,spec_ok] using UScalar.hcast_inBounds_spec .I128 m castFit
  have upperCall : PI_LO + 1#i128 = ok piUpper := by with_unfolding_all rfl
  have piLowValue : PI_LO.val = 884279719003555 := by with_unfolding_all rfl
  have piHighValue : (piUpper).val = 884279719003556 := rfl
  have fits (a : I128) (lo : 0 ≤ a.val) (hi : a.val ≤ 2 ^ 50) :
      ∃ word : I128, a * UScalar.hcast .I128 m = ok word ∧ word.val = a.val * (m.val : ℤ) := by
    have lower : I128.min ≤ a.val * (UScalar.hcast .I128 m).val := by
      rw [exactCast]
      exact (by norm_num [I128.min,I128.numBits] : I128.min ≤ 0).trans (mul_nonneg lo nonnegative)
    have upper : a.val * (UScalar.hcast .I128 m).val ≤ I128.max := by
      rw [exactCast]
      exact (mul_le_mul hi smallInt nonnegative (by positivity)).trans
        (by norm_num [I128.max,I128.numBits])
    obtain ⟨word,call,value⟩ := spec_imp_exists (I128.mul_spec lower upper)
    exact ⟨word,call,by rwa [exactCast] at value⟩
  obtain ⟨low,lowCall,lowValue⟩ := fits PI_LO (by rw [piLowValue]; decide) (by rw [piLowValue]; decide)
  obtain ⟨high,highCall,highValue⟩ := fits piUpper (by rw [piHighValue]; decide) (by rw [piHighValue]; decide)
  exact ⟨exactCast,upperCall,low,high,lowCall,highCall,
    by rwa [piLowValue] at lowValue, by rwa [piHighValue] at highValue⟩

end Navier.XPatchIntegralCapture.ModeOperands

/-- info: 'Navier.XPatchIntegralCapture.ModeOperands.numerator_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.ModeOperands.numerator_returns

/-- info: 'Navier.XPatchIntegralCapture.ModeOperands.divisor_words_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.ModeOperands.divisor_words_return
