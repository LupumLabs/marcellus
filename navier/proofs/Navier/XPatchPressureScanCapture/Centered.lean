import Navier.XPatchPressureScanCapture.Admission
import Navier.XPatchPressureScanCapture.Arithmetic

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureScanCapture
open cartesian.grid3 (Axis3 Grid3)
open cartesian.stokes3.stress.patch (PatchOrientation3)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open cartesian.stokes3.certificate.patch_pressure
open Navier.Grid3
open Navier.Grid3.FaceTable (Cells axisPosition wordOfFin wordOfFin_val)
open Navier.PeriodicPatchTractionSource.Term (Q48Contains)

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

structure TablesFit (inputs : PatchInputs) : Prop where
  x : (retainedTable inputs .X).val.length = nx inputs.grid.layout
  y : (retainedTable inputs .Y).val.length = ny inputs.grid.layout
  z : (retainedTable inputs .Z).val.length = nz inputs.grid.layout

private abbrev zeroSlot : Fin (2#usize).val := ⟨0, by decide⟩

private def nativeRow {n : Nat} (table : Table) (count : table.val.length = n)
    (position : Fin n) : Array PatchWeight3 2#usize :=
  table.val[position.val]'(by rw [count]; exact position.isLt)

private theorem row_call {bound : Usize} (table : Table) (count : table.val.length = bound.val)
    (position : Fin bound.val) :
    Slice.index_usize table (wordOfFin bound position) = ok (nativeRow table count position) := by
  have inside : (wordOfFin bound position).val < table.val.length := by
    simpa only [wordOfFin_val, count] using position.isLt
  obtain ⟨item, called, selected⟩ :=
    spec_imp_exists (Slice.index_usize_spec table _ (by simpa only [Slice.length] using inside))
  simpa only [selected, nativeRow, wordOfFin_val] using called

def rowWeights (inputs : PatchInputs) (fit : TablesFit inputs)
    (admitted : AdmittedIntegerLayout inputs.grid.layout) (cell : Cells inputs.grid.layout) :
    PatchWeight3 × PatchWeight3 × PatchWeight3 :=
  let xyz := Coordinates.decode inputs.grid.layout admitted cell
  (arrayAt (nativeRow (retainedTable inputs .X) fit.x xyz.1) zeroSlot,
   arrayAt (nativeRow (retainedTable inputs .Y) fit.y xyz.2.1) zeroSlot,
   arrayAt (nativeRow (retainedTable inputs .Z) fit.z xyz.2.2) zeroSlot)

def FactorBounds (inputs : PatchInputs) (fit : TablesFit inputs)
    (admitted : AdmittedIntegerLayout inputs.grid.layout)
    (factors : Cells inputs.grid.layout → ℝ × ℝ × ℝ) : Prop :=
  ∀ cell, let weights := rowWeights inputs fit admitted cell
          Q48Contains weights.1 (factors cell).1 ∧
          Q48Contains weights.2.1 (factors cell).2.1 ∧
          Q48Contains weights.2.2 (factors cell).2.2

def pressureSign : PatchOrientation3 → ℝ
  | .Positive => -1
  | .Negative => 1

def centeredFactor (orientation : PatchOrientation3) (area mean : ℝ) (xyz : ℝ × ℝ × ℝ) : ℝ :=
  area * (pressureSign orientation * (xyz.1 * xyz.2.1 * xyz.2.2 - mean))

private theorem pressure_sign_real (x out : Enclosure) (orientation : PatchOrientation3) {z : ℝ}
    (inside : RepresentsReal x z)
    (actual : pressure_sign x orientation = ok out) :
    RepresentsReal out (pressureSign orientation * z) := by
  cases orientation with
  | Positive =>
    have signed := negate_real inside actual
    simpa only [pressureSign, neg_one_mul] using signed
  | Negative =>
    have same : x = out := Result.ok.inj actual
    simpa only [pressureSign, one_mul, same] using inside

private theorem bind_ok {T U : Type} (call : Result T) (next : T → Result U) (out : U)
    (actual : (do let returned ← call; next returned) = ok out) :
    ∃ returned, call = ok returned ∧ next returned = ok out := by
  cases call with
  | fail error => cases actual
  | div => cases actual
  | ok returned => exact ⟨returned, rfl, actual⟩

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

private theorem option_some {T E : Type} (item : T) (error : E) :
    NavierXPatchPressureScanCapture.core.option.Option.ok_or (some item) error =
      ok (.Ok item) := rfl

private theorem first {T : Type} (x y z : T) :
    Array.index_usize (Array.make 3#usize [x,y,z]) 0#usize = ok x := rfl

private theorem second {T : Type} (x y z : T) :
    Array.index_usize (Array.make 3#usize [x,y,z]) 1#usize = ok y := rfl

private theorem third {T : Type} (x y z : T) :
    Array.index_usize (Array.make 3#usize [x,y,z]) 2#usize = ok z := rfl

/-- The actual centered row reads three original slot-zero Q48 intervals and
applies the negative pressure sign with the original patch orientation. -/
theorem centered_row_real (inputs : PatchInputs) (fit : TablesFit inputs)
    (admitted : AdmittedIntegerLayout inputs.grid.layout) (cell : Cells inputs.grid.layout)
    (factors : Cells inputs.grid.layout → ℝ × ℝ × ℝ)
    (weights : FactorBounds inputs fit admitted factors)
    (area mean out : Enclosure) (a m : ℝ)
    (areaRep : RepresentsReal area a) (meanRep : RepresentsReal mean m)
    (actual : centered_row inputs area mean (wordOfFin inputs.grid.layout.cells cell) = ok (.Ok out)) :
    RepresentsReal out (centeredFactor inputs.patch.orientation a m (factors cell)) := by
  let grid := inputs.grid.layout
  let xyz := Coordinates.decode grid admitted cell
  let coord := Coordinates.triple grid xyz
  let cx := wordOfFin (component grid.shape 0) xyz.1
  let cy := wordOfFin (component grid.shape 1) xyz.2.1
  let cz := wordOfFin (component grid.shape 2) xyz.2.2
  let tx := retainedTable inputs .X
  let ty := retainedTable inputs .Y
  let tz := retainedTable inputs .Z
  let rx := nativeRow tx fit.x xyz.1
  let ry := nativeRow ty fit.y xyz.2.1
  let rz := nativeRow tz fit.z xyz.2.2
  let wx := arrayAt rx zeroSlot
  let wy := arrayAt ry zeroSlot
  let wz := arrayAt rz zeroSlot
  have coordsCall : NavierXPatchPressureScanCapture.cartesian.grid3.Grid3.coordinates inputs.grid
      (wordOfFin inputs.grid.layout.cells cell) = ok (some coord) :=
    Coordinates.decode_source grid admitted cell
  have cxCall : Array.index_usize coord 0#usize = ok cx := first _ _ _
  have cyCall : Array.index_usize coord 1#usize = ok cy := second _ _ _
  have czCall : Array.index_usize coord 2#usize = ok cz := third _ _ _
  have txCall : Array.index_usize inputs.tables 0#usize = ok tx :=
    arrayAt_call inputs.tables (axisPosition (.X : Axis3))
  have tyCall : Array.index_usize inputs.tables 1#usize = ok ty :=
    arrayAt_call inputs.tables (axisPosition (.Y : Axis3))
  have tzCall : Array.index_usize inputs.tables 2#usize = ok tz :=
    arrayAt_call inputs.tables (axisPosition (.Z : Axis3))
  have rxCall : Slice.index_usize tx cx = ok rx := row_call tx fit.x xyz.1
  have ryCall : Slice.index_usize ty cy = ok ry := row_call ty fit.y xyz.2.1
  have rzCall : Slice.index_usize tz cz = ok rz := row_call tz fit.z xyz.2.2
  have wxCall : Array.index_usize rx 0#usize = ok wx := arrayAt_call rx zeroSlot
  have wyCall : Array.index_usize ry 0#usize = ok wy := arrayAt_call ry zeroSlot
  have wzCall : Array.index_usize rz 0#usize = ok wz := arrayAt_call rz zeroSlot
  have ⟨bx, byy, bz⟩ := weights cell
  unfold centered_row at actual
  simp only [coordsCall, option_some, branch_ok, bind_tc_ok, cxCall, cyCall, czCall,
    txCall, tyCall, tzCall, rxCall, wxCall] at actual
  obtain ⟨status, xCall, actual⟩ := bind_ok (table_weight wx .X cx) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok x => simp only [branch_ok, bind_tc_ok, ryCall, wyCall] at actual
  obtain ⟨status, yCall, actual⟩ := bind_ok (table_weight wy .Y cy) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok y => simp only [branch_ok, bind_tc_ok, rzCall, wzCall] at actual
  obtain ⟨status, zCall, actual⟩ := bind_ok (table_weight wz .Z cz) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok z => simp only [branch_ok, bind_tc_ok] at actual
  have xRep := table_weight_real wx .X cx x bx xCall
  have yRep := table_weight_real wy .Y cy y byy yCall
  have zRep := table_weight_real wz .Z cz z bz zCall
  obtain ⟨status, xyCall, actual⟩ := bind_ok (cartesian.stokes3.certificate.dyadic.Enclosure.multiply x y) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok xy => simp only [branch_ok, bind_tc_ok] at actual
  have xyRep := multiply_real xRep yRep xyCall
  obtain ⟨status, xyzCall, actual⟩ := bind_ok (cartesian.stokes3.certificate.dyadic.Enclosure.multiply xy z) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok xyzProd => simp only [branch_ok, bind_tc_ok] at actual
  have xyzRep := multiply_real xyRep zRep xyzCall
  obtain ⟨status, centeredCall, actual⟩ :=
    bind_ok (cartesian.stokes3.certificate.dyadic.Enclosure.subtract xyzProd mean) _ _ actual
  cases status
  case Err reason => cases actual
  case' Ok centered => simp only [branch_ok, bind_tc_ok,
    cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.orientation] at actual
  have centeredRep := subtract_real xyzRep meanRep centeredCall
  obtain ⟨signed, signedCall, actual⟩ := bind_ok (pressure_sign centered inputs.patch.orientation) _ _ actual
  obtain ⟨status, productCall, actual⟩ := bind_ok (cartesian.stokes3.certificate.dyadic.Enclosure.multiply area signed) _ _ actual
  cases status with
  | Err reason => cases actual
  | Ok result =>
    have same : result = out := core.result.Result.Ok.inj (Result.ok.inj actual)
    subst out
    exact multiply_real areaRep (pressure_sign_real centered signed _ centeredRep signedCall) productCall

end

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.centered_row_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.centered_row_real
