import Navier.Grid3.XPatchPressureGauge
import Navier.PeriodicPatchTractionSource.Term

/-! Compose the actual X-normal term and gauge intervals before rounding.
Stored table bounds, original-word frame capture and the outer native
reduction remain separate caller facts. -/

open Aeneas Aeneas.Std Result Finset NavierPeriodicPatchTractionSource
open NavierGrid3Source.cartesian.grid3.layout
open Navier.PeriodicPatchTractionSource

namespace Navier.Grid3.XPatchPressureTerm

open cartesian.stokes3.stress.patch.arithmetic (Integer Interval)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open XPatchPressure (StoredWeight Tables TablesEnclose Words)

set_option autoImplicit false

variable {grid : Layout3} (admitted : AdmittedIntegerLayout grid)

private def nativeWeight (stored : StoredWeight) : PatchWeight3 :=
  ⟨stored.lower, stored.upper⟩

/-- The diagonal X reduction reads slot zero on each axis, in X,Y,Z order. -/
noncomputable def weightsAt (tables : Tables grid) (cell : FaceTable.Cells grid) : Array PatchWeight3 3#usize :=
  let coords := Coordinates.decode grid admitted cell
  Array.make 3#usize [nativeWeight (tables.x coords.1 0), nativeWeight (tables.y coords.2.1 0),
    nativeWeight (tables.z coords.2.2 0)]

private theorem term_endpoints (words : Words) (tables : Tables grid) (table : TablesEnclose words tables)
    (sample : FaceTable.Cells grid → U64) (cell : FaceTable.Cells grid) (output : Interval)
    (actual : cartesian.stokes3.stress.patch.kernel.term (sample cell) (XPatchPressureGauge.lengths words)
      (weightsAt admitted tables cell) = ok (.Ok output)) :
    Gauge.dyadic 3366 output.lower ≤ XPatchPressure.rawWeight admitted words cell * XPatchPressure.decode sample cell ∧
    XPatchPressure.rawWeight admitted words cell * XPatchPressure.decode sample cell ≤ Gauge.dyadic 3366 output.upper := by
  let coords := Coordinates.decode grid admitted cell
  let x := XPatchPressure.point (nx grid) words.plane.value coords.1
  let y := XPatchPressure.integral (ny grid) words.startY.value words.spanY.value coords.2.1
  let z := XPatchPressure.integral (nz grid) words.startZ.value words.spanZ.value coords.2.2
  have selected := XPatchPressure.selected_weight_contains admitted words tables table cell
  have inX : Term.Q48Contains (Term.weight0 (weightsAt admitted tables cell)) x := selected.2.1
  have inY : Term.Q48Contains (Term.weight1 (weightsAt admitted tables cell)) y := selected.2.2.1
  have inZ : Term.Q48Contains (Term.weight2 (weightsAt admitted tables cell)) z := selected.2.2.2
  have bounds := (Term.term_successful (sample cell) (XPatchPressureGauge.lengths words)
    (weightsAt admitted tables cell) output x y z inX inY inZ actual).2.2.2
  have wordY : Gauge.length0 (XPatchPressureGauge.lengths words) = words.lengthY := rfl
  have wordZ : Gauge.length1 (XPatchPressureGauge.lengths words) = words.lengthZ := rfl
  simpa only [wordY, wordZ, XPatchPressureGauge.decoded_same, XPatchPressure.rawWeight,
    XPatchPressure.lengthProduct, XPatchPressure.decode, mul_assoc, mul_left_comm, mul_comm] using bounds

/-- Summing the actual leaf endpoint values and applying orientation once
encloses the exact fold of the original X-normal stress and pressure words. -/
theorem fold_enclosed_of_calls (words : Words) (tables : Tables grid) (table : TablesEnclose words tables)
    (sample pressure : FaceTable.Cells grid → U64) (terms : FaceTable.Cells grid → Interval)
    (sum : Integer) (gauge : Interval)
    (calledTerm : ∀ cell, cartesian.stokes3.stress.patch.kernel.term (sample cell)
      (XPatchPressureGauge.lengths words) (weightsAt admitted tables cell) = ok (.Ok (terms cell)))
    (summed : PressureSum.accumulate (List.ofFn pressure) PressureSum.initial = ok (.Ok sum))
    (calledGauge : cartesian.stokes3.stress.patch.kernel.gauge sum (XPatchPressureGauge.lengths words)
      (XPatchPressureGauge.spans words) grid.cells = ok (.Ok gauge)) :
    let lo := (∑ cell, Gauge.dyadic 3366 (terms cell).lower) + Gauge.dyadic 3366 gauge.lower
    let hi := (∑ cell, Gauge.dyadic 3366 (terms cell).upper) + Gauge.dyadic 3366 gauge.upper
    (if words.negative then -hi else lo) ≤
      XPatchPressure.fold admitted words (XPatchPressure.decode sample) (XPatchPressure.decode pressure) ∧
    XPatchPressure.fold admitted words (XPatchPressure.decode sample) (XPatchPressure.decode pressure) ≤
      (if words.negative then -lo else hi) :=
  XPatchPressure.fold_enclosed admitted words sample pressure _ _ _ _
    (fun cell => term_endpoints admitted words tables table sample cell (terms cell) (calledTerm cell))
    (XPatchPressureGauge.endpoints grid words pressure sum gauge summed calledGauge)

end Navier.Grid3.XPatchPressureTerm

/-- info: 'Navier.Grid3.XPatchPressureTerm.fold_enclosed_of_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressureTerm.fold_enclosed_of_calls
