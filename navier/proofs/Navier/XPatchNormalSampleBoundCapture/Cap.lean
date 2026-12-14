import Navier.XPatchNormalSampleBoundCapture.Compare
import Navier.XPatchNormalSampleBoundCapture.Widen
import Mathlib.Data.Real.Basic

open Aeneas Aeneas.Std Result WP
open NavierXPatchNormalSampleBoundCapture
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic

namespace Navier.XPatchNormalSampleBoundCapture.Cap

open cartesian.stokes3.stress.patch.normal_sample_bound

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10800

def binaryUnits (word : binary64.Nonnegative) : Nat :=
  word.significand.val * 2 ^ word.shift.val

private theorem parts_call (word : binary64.Nonnegative) :
    binary64.Nonnegative.parts word = ok (word.significand, word.shift) := rfl

private theorem wide_limbs_call : WIDE_LIMBS = 168#usize := by
  unfold WIDE_LIMBS
  rfl

private theorem bound_denote (word : U64) :
    denote (⟨Array.make 1#usize [word]⟩ : reference.Register 1#usize) = word.val := by
  simp [denote, show (1#usize : Usize).val = 1 from rfl, value_succ, value_zero, Array.make]

private theorem bit_width : radix ^ (168#usize).val = 2 ^ (10752 : Nat) := by
  rw [radix, ← pow_mul]
  rfl

/-- A successful actual final comparison returns the exact integer cap test.
The shift premises are the bounds of decoded finite binary64 operands. -/
theorem capped_product_units (magnitude : reference.Register 104#usize)
    (y z cap : binary64.Nonnegative)
    (yShift : y.shift.val ≤ 2045) (zShift : z.shift.val ≤ 2045) (capShift : cap.shift.val ≤ 2045)
    (passed : Bool) (actual : capped_product magnitude y z cap = ok (.Ok passed)) :
    passed = true ↔ denote magnitude * binaryUnits y * binaryUnits z ≤ binaryUnits cap * 2 ^ 4440 := by
  obtain ⟨wide, widened, exactWide, _, _⟩ := Widen.exact 168#usize magnitude (by decide)
  obtain ⟨⟨wideY, carryY⟩, timesY, valueY⟩ := spec_imp_exists (mul_word_spec wide y.significand)
  obtain ⟨⟨product, carryZ⟩, timesZ, valueZ⟩ := spec_imp_exists (mul_word_spec wideY z.significand)
  have timesY' : reference.Register.mul_word wide y.significand = ok (wideY, carryY) := timesY
  have timesZ' : reference.Register.mul_word wideY z.significand = ok (product, carryZ) := timesZ
  obtain ⟨shift, shiftCall, shiftValue⟩ := spec_imp_exists
    (Usize.add_spec (x := y.shift) (y := z.shift) (by scalar_tac))
  obtain ⟨totalCapShift, totalCapCall, totalCapValue⟩ := spec_imp_exists
    (Usize.add_spec (x := 4440#usize) (y := cap.shift) (by scalar_tac))
  have combinedShift : shift.val = y.shift.val + z.shift.val := by scalar_tac
  have boundShift : totalCapShift.val = 4440 + cap.shift.val := by scalar_tac
  obtain ⟨highest, highestCall, highestValue⟩ := spec_imp_exists (highest_bit_spec product)
  have highestCall' : reference.Register.highest_bit product = ok highest := highestCall
  let bound : reference.Register 1#usize := ⟨Array.make 1#usize [cap.significand]⟩
  have boundCall : reference.Register.from_limbs (Array.make 1#usize [cap.significand]) = ok bound := rfl
  have boundValue : denote bound = cap.significand.val := bound_denote _
  have capFits : denote bound * 2 ^ totalCapShift.val < radix ^ (168#usize).val := by
    rw [boundValue, bit_width]
    have significandFits : cap.significand.val < 2 ^ (64 : Nat) := cap.significand.hBounds
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right significandFits (Nat.two_pow_pos _)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have fullComparison (productFits : denote product * 2 ^ shift.val < radix ^ (168#usize).val)
      (called : capped_product_loop0 product shift cap.shift bound 168#usize = ok passed) :
      passed = true ↔ denote product * 2 ^ shift.val ≤ denote bound * 2 ^ totalCapShift.val := by
    have compared := Compare.loop0_spec product shift cap.shift bound 168#usize totalCapShift totalCapCall
    simpa only [called, spec_ok, Nat.mod_eq_of_lt productFits, Nat.mod_eq_of_lt capFits] using compared
  with_unfolding_all
    simp! only [capped_product, widened, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, parts_call,
      timesY', timesZ', shiftCall, highestCall', boundCall, wide_limbs_call] at actual
  have yZero : carryY = 0#u64 := by
    by_contra nonzero
    have flag : (carryY != 0#u64) = true := by simp [nonzero]
    simp only [flag, ↓reduceIte] at actual
    cases actual
  have zZero : carryZ = 0#u64 := by
    by_contra nonzero
    have flag : (carryZ != 0#u64) = true := by simp [nonzero]
    simp only [yZero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, flag] at actual
    cases actual
  simp only [yZero, zZero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at actual
  have measuredY : denote wideY = denote magnitude * y.significand.val := by
    simpa only [yZero, exactWide, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero] using valueY
  have measuredZ : denote product = denote wideY * z.significand.val := by
    simpa only [zZero, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero] using valueZ
  have leftUnits : denote product * 2 ^ shift.val = denote magnitude * binaryUnits y * binaryUnits z := by
    rw [measuredZ, measuredY, combinedShift, pow_add, binaryUnits, binaryUnits]
    ac_rfl
  have rightUnits : denote bound * 2 ^ totalCapShift.val = binaryUnits cap * 2 ^ 4440 := by
    rw [boundValue, boundShift, pow_add, binaryUnits]
    ac_rfl
  suffices compared : passed = true ↔ denote product * 2 ^ shift.val ≤
      denote bound * 2 ^ totalCapShift.val by
    rwa [leftUnits, rightUnits] at compared
  cases highest with
  | none =>
    have zero : denote product = 0 := highestValue
    have fitZero : denote product * 2 ^ shift.val < radix ^ (168#usize).val := by
      simp only [zero, zero_mul]
      exact Nat.pow_pos (by decide)
    obtain ⟨returned, compareCalled, compareReturn⟩ :=
      Navier.PeriodicPatchTractionSource.SharedArithmetic.bind_success _ _ _ actual
    cases compareReturn
    exact fullComparison fitZero compareCalled
  | some position =>
    obtain ⟨limbBound, bitBound, _, numberBound⟩ := highestValue
    obtain ⟨scaled, scaledCall, scaledValue⟩ := spec_imp_exists
      (Usize.mul_spec (x := position.limb) (y := 64#usize) (by scalar_tac))
    have bitValue : (UScalar.cast .Usize position.bit).val = position.bit.val :=
      U32.cast_Usize_val_eq _
    obtain ⟨bit, bitCall, bitExact⟩ := spec_imp_exists
      (Usize.add_spec (x := scaled) (y := UScalar.cast .Usize position.bit) (by scalar_tac))
    obtain ⟨ending, endingCall, endingValue⟩ := spec_imp_exists
      (Usize.add_spec (x := bit) (y := shift) (by scalar_tac))
    obtain ⟨width, widthCall, widthValue⟩ := spec_imp_exists
      (Usize.mul_spec (x := 168#usize) (y := 64#usize) (by scalar_tac))
    have endingExact : ending.val = 64 * position.limb.val + position.bit.val + shift.val := by
      scalar_tac
    have widthExact : width.val = 10752 := by scalar_tac
    have limbCall : reference.BitPosition.impl.limb position = ok position.limb := rfl
    have bitRead : reference.BitPosition.impl.bit position = ok position.bit := rfl
    simp only [limbCall, bitRead, scaledCall, lift, bitCall, endingCall, widthCall, bind_tc_ok] at actual
    have within : ¬ending ≥ width := by
      intro exceeded
      rw [if_pos exceeded] at actual
      cases actual
    rw [if_neg within] at actual
    have endingBound : ending.val < width.val := by scalar_tac
    have productFits : denote product * 2 ^ shift.val < radix ^ (168#usize).val := by
      have shifted := Nat.mul_lt_mul_of_pos_right numberBound (Nat.two_pow_pos shift.val)
      rw [← pow_add] at shifted
      rw [bit_width]
      exact lt_of_lt_of_le shifted (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨returned, compareCalled, compareReturn⟩ :=
      Navier.PeriodicPatchTractionSource.SharedArithmetic.bind_success _ _ _ actual
    cases compareReturn
    exact fullComparison productFits compareCalled

/-- The two tangent factors use the binary64 lattice. The accumulated signed
interval contributes an absolute endpoint in units of 2⁻³³⁶⁶, so the left
numerator here has physical units of 2⁻⁵⁵¹⁴. -/
theorem capped_product_real (magnitude : reference.Register 104#usize)
    (y z cap : binary64.Nonnegative)
    (yShift : y.shift.val ≤ 2045) (zShift : z.shift.val ≤ 2045) (capShift : cap.shift.val ≤ 2045)
    (passed : Bool) (actual : capped_product magnitude y z cap = ok (.Ok passed)) :
    passed = true ↔
      ((denote magnitude * binaryUnits y * binaryUnits z : Nat) : ℝ) / 2 ^ 5514 ≤
        (binaryUnits cap : ℝ) / 2 ^ 1074 := by
  rw [capped_product_units magnitude y z cap yShift zShift capShift passed actual]
  have positive : 0 < (2 : ℝ) ^ (5514 : Nat) := pow_pos (by norm_num) _
  have split : (2 : ℝ) ^ (5514 : Nat) = (2 : ℝ) ^ (1074 : Nat) * (2 : ℝ) ^ (4440 : Nat) := by
    rw [← pow_add]
  rw [div_le_iff₀ positive, split, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos (by norm_num) _))]
  exact_mod_cast Iff.rfl

end Navier.XPatchNormalSampleBoundCapture.Cap

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Cap.capped_product_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Cap.capped_product_real
