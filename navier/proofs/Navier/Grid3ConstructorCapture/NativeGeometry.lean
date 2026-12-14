import Navier.Grid3ConstructorCapture.ScaledFuns
import Navier.Grid3ConstructorCapture.Meaning

/-! The constructor's numerical calls are the captured Scaled bodies with
word-level IEEE primitive bindings. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result
open NavierGrid3ConstructorCapture (F64 GeometryOperations)
open NavierGrid3ConstructorCapture.cartesian.grid (GridLimits)
open NavierGrid3ConstructorCapture.cartesian.grid3 (Grid3)
open NavierGrid3ConstructorCapture.cartesian.grid3.Grid3 (new)
open NavierGrid3ConstructorCapture.scaled (Scaled)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.Grid3 (Triple)

set_option autoImplicit false

def nativeGeometry : GeometryOperations where
  isFinite := NavierGrid3ConstructorCapture.core.f64.F64.is_finite
  nonpositiveLength length := ok (decide (rationalWord length.bits ≤ 0))
  countWord := NavierGrid3ConstructorCapture.cartesian.grid3.grid3_count_word
  scaledNew := Scaled.new
  scaledDiv := Scaled.div
  scaledMul := Scaled.mul
  scaledRound := Scaled.round

theorem nativeGeometry_words : GeometryWordLaws nativeGeometry :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem native_geometry_successful (shape : Triple) (lengths : GridWords)
    (limits : GridLimits) (grid : Grid3)
    (actual : new nativeGeometry shape lengths limits = ok (.Ok grid)) :
    Constructed nativeGeometry shape lengths limits grid :=
  successful nativeGeometry nativeGeometry_words shape lengths limits grid actual

end Navier.Grid3ConstructorCapture

/-- info: 'Navier.Grid3ConstructorCapture.native_geometry_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.native_geometry_successful
