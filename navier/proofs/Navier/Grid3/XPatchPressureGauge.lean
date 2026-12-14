import Navier.Grid3.XPatchPressure
import Navier.PeriodicPatchTractionSource.PressureSum

/-! The X-normal gauge call and the exact patch fold use the same two
tangential lengths, two spans and complete list of original pressure words. -/

open Aeneas Aeneas.Std Result NavierPeriodicPatchTractionSource
open NavierGrid3Source.cartesian.grid3.layout
open Navier.PeriodicPatchTractionSource

namespace Navier.Grid3.XPatchPressureGauge

open Navier.SourceProofs.Arithmetic
open Navier.Semantics.PressureBounds (mean)
open cartesian.stokes3.stress.patch (TurnSpan3)
open cartesian.stokes3.stress.patch.arithmetic (Integer Interval)

set_option autoImplicit false

def lengths (words : XPatchPressure.Words) : Array U64 2#usize :=
  Array.make 2#usize [words.lengthY, words.lengthZ]

def spans (words : XPatchPressure.Words) : Array TurnSpan3 2#usize :=
  Array.make 2#usize [⟨words.spanY.numerator, words.spanY.denominator⟩,
    ⟨words.spanZ.numerator, words.spanZ.denominator⟩]

theorem decoded_same (word : U64) : Word104.decoded word = (TripleRow.rationalWord word : ℝ) := by
  have units : Word104.units word = Signed.signedWord word := by
    unfold Word104.units SharedArithmetic.signed Signed.signedWord
    by_cases sign : word.val / 2 ^ 63 = 0
    · have flag : decide (word.val / 2 ^ 63 ≠ 0) = false := decide_eq_false (fun nonzero => nonzero sign)
      rw [flag, if_pos sign]
      rfl
    · have flag : decide (word.val / 2 ^ 63 ≠ 0) = true := decide_eq_true sign
      rw [flag, if_neg sign]
      rfl
  rw [Word104.decoded, TripleRow.rationalWord, units, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat]

/-- The actual emitted gauge interval supplies the gauge premise of
`XPatchPressure.fold_enclosed`. Endpoint orientation belongs to that fold. -/
theorem endpoints (grid : Layout3) (words : XPatchPressure.Words) (pressure : FaceTable.Cells grid → U64)
    (sum : Integer) (output : Interval)
    (summed : PressureSum.accumulate (List.ofFn pressure) PressureSum.initial = ok (.Ok sum))
    (actual : cartesian.stokes3.stress.patch.kernel.gauge sum (lengths words) (spans words) grid.cells =
      ok (.Ok output)) :
    Gauge.dyadic 3366 output.lower ≤ XPatchPressure.area words * mean (XPatchPressure.decode pressure) ∧
    XPatchPressure.area words * mean (XPatchPressure.decode pressure) ≤ Gauge.dyadic 3366 output.upper := by
  have y : Gauge.length0 (lengths words) = words.lengthY := rfl
  have z : Gauge.length1 (lengths words) = words.lengthZ := rfl
  have spanY : Gauge.spanValue (Gauge.span0 (spans words)) = words.spanY.value := rfl
  have spanZ : Gauge.spanValue (Gauge.span1 (spans words)) = words.spanZ.value := rfl
  have conclusion := PressureSum.gauge_after_pressure_sum grid.cells pressure (lengths words)
    (spans words) sum output summed actual
  simpa only [y, z, spanY, spanZ, decoded_same, XPatchPressure.area, XPatchPressure.lengthProduct,
    mean, XPatchPressure.decode] using conclusion.2

end Navier.Grid3.XPatchPressureGauge

/-- info: 'Navier.Grid3.XPatchPressureGauge.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressureGauge.endpoints
