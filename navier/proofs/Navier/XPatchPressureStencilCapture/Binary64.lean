import Navier.XPatchPressureStencilCapture.Integer
import Navier.Stokes3DyadicShiftCapture.Interval
import Navier.Arithmetic.TripleRow

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureStencilCapture
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.SourceProofs.Arithmetic.Signed (scaledFinite decoded_signed)
open Navier.SourceProofs.Arithmetic.DecodedProduct (scaledMagnitude)
open NavierStokes3DyadicShiftCapture (value value_of_shift shift_enclosure_spec shift_preserves_normalization)
open NavierStokes3DyadicProductCapture (NormalizedEndpoints Contains)

namespace Navier.XPatchPressureStencilCapture.Binary64

open cartesian.stokes3.certificate.patch_pressure
open cartesian.stokes3.certificate.dyadic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem signed_significand (magnitude : I128) (negative : Bool) (nonnegative : 0 ≤ magnitude.val) :
    ∃ integer, (if negative then -. magnitude else ok magnitude) = ok integer ∧
      integer.val = if negative then -magnitude.val else magnitude.val := by
  cases negative
  · exact ⟨magnitude, rfl, rfl⟩
  · have safe : magnitude ≠ IScalar.min .I128 := by scalar_tac
    obtain ⟨integer, called, denoted⟩ := spec_imp_exists (IScalar.neg_step magnitude safe)
    exact ⟨integer, called, denoted⟩

private theorem scale (negative : Bool) (sig shift : Nat) :
    ((if negative then -(sig : ℤ) else (sig : ℤ)) : ℚ) * (2 : ℚ) ^ ((shift : ℤ) - 1074) =
      ((if negative then -((sig * 2 ^ shift : Nat) : ℤ) else (sig * 2 ^ shift : Nat) : ℤ) : ℚ) /
        (2 : ℚ) ^ (1074 : Nat) := by
  rw [zpow_sub₀ (by decide : (2 : ℚ) ≠ 0),
    show (1074 : ℤ) = ((1074 : Nat) : ℤ) from rfl, zpow_natCast, zpow_natCast]
  cases negative <;> simp [mul_div_assoc, neg_mul, neg_div]

/-- The exact borrowed binary64 decoder followed by the emitted normalizer
and checked shift yields the original point, including subnormals and zeros. -/
theorem finite_point_exact (word : U64) (decoded : binary64.Finite) (output : Enclosure)
    (wordCall : binary64.Finite.from_bits word = ok (some decoded))
    (actual : finite_point decoded = ok (.Ok output)) :
    NormalizedEndpoints output ∧ value output.lo = rationalWord word ∧ value output.hi = rationalWord word := by
  have decodedSpec : FiniteDecoded word decoded := finite_decoded_return word decoded wordCall
  have sigSmall : decoded.magnitude.significand.val < 2 ^ 53 := decodedSpec.1.2.2.1
  have shiftSmall : decoded.magnitude.shift.val ≤ 2045 := decodedSpec.1.2.2.2
  let magnitude := UScalar.hcast .I128 decoded.magnitude.significand
  have magnitudeValue : magnitude.val = (decoded.magnitude.significand.val : ℤ) := by
    have spec := NavierStokes3NormalHeatDecayCapture.from_u64_spec decoded.magnitude.significand
    simpa only [NavierStokes3NormalHeatDecayCapture.I128.Insts.CoreConvertFromU64.from, spec_ok] using spec
  have castCall : I128.Insts.CoreConvertFromU64.from decoded.magnitude.significand = ok magnitude := rfl
  obtain ⟨integer, integerCall, integerValue⟩ := signed_significand magnitude decoded.negative (by
    rw [magnitudeValue]
    positivity)
  have integerExact : integer.val =
      if decoded.negative then -(decoded.magnitude.significand.val : ℤ) else
        (decoded.magnitude.significand.val : ℤ) := by
    simpa only [magnitudeValue] using integerValue
  have small : integer.val.natAbs < 2 ^ 120 := by
    rw [integerExact]
    cases decoded.negative <;>
      simpa only [Bool.false_eq_true, if_false, if_true, Int.natAbs_neg, Int.natAbs_natCast]
        using (lt_of_lt_of_le sigSmall (by decide : (2 : Nat) ^ 53 ≤ 2 ^ 120))
  obtain ⟨initial, normalized, initialNormal, lo, hi⟩ := Integer.enclosure_integer_exact integer small
  have castShift : (UScalar.hcast .I32 decoded.magnitude.shift).val = (decoded.magnitude.shift.val : ℤ) := by
    simpa only [lift, spec_ok] using
      UScalar.hcast_inBounds_spec .I32 decoded.magnitude.shift (by scalar_tac)
  obtain ⟨shift, shiftCall, shiftValue⟩ := spec_imp_exists
    (I32.sub_spec (x := UScalar.hcast .I32 decoded.magnitude.shift) (y := 1074#i32) (by scalar_tac) (by scalar_tac))
  have shiftExact : shift.val = (decoded.magnitude.shift.val : ℤ) - 1074 := by scalar_tac
  have partCall : binary64.Nonnegative.parts decoded.magnitude =
      ok (decoded.magnitude.significand, decoded.magnitude.shift) := rfl
  have magnitudeRead : binary64.Finite.impl.magnitude decoded = ok decoded.magnitude := rfl
  have negativeRead : binary64.Finite.is_negative decoded = ok decoded.negative := rfl
  have signCall : (if decoded.negative then -. (UScalar.hcast .I128 decoded.magnitude.significand)
      else ok magnitude) = ok integer := integerCall
  have shifted : NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.capture_roots.shift_enclosure
      initial shift = ok (.Ok output) := by
    unfold finite_point at actual
    simp only [magnitudeRead, partCall, bind_tc_ok] at actual
    with_unfolding_all
      simp! only [castCall, negativeRead, signCall, normalized, lift, shiftCall, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch] at actual
    exact actual
  obtain ⟨returned, returnedCall, shiftMeaning⟩ := shift_enclosure_spec initial shift
  rw [shifted] at returnedCall
  cases returnedCall
  have number : (integer.val : ℚ) * (2 : ℚ) ^ shift.val = rationalWord word := by
    rw [integerExact, shiftExact, rationalWord, ← decoded_signed word decoded decodedSpec]
    simpa only [scaledFinite, scaledMagnitude, apply_ite, Int.cast_neg] using
      scale decoded.negative decoded.magnitude.significand.val decoded.magnitude.shift.val
  exact ⟨shift_preserves_normalization shifted initialNormal.1 initialNormal.2,
    (value_of_shift shiftMeaning.1).trans (lo.symm ▸ number),
    (value_of_shift shiftMeaning.2).trans (hi.symm ▸ number)⟩

end Navier.XPatchPressureStencilCapture.Binary64

/-- info: 'Navier.XPatchPressureStencilCapture.Binary64.finite_point_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureStencilCapture.Binary64.finite_point_exact
