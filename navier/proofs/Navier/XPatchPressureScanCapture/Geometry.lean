import Navier.XPatchPressureScanCapture.Push
import Navier.XPatchPressureScanCapture.Setup
import Navier.XPatchPressureLaplacianCapture.Model

open Aeneas Aeneas.Std Result
open NavierXPatchPressureScanCapture
open cartesian.grid3
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.radau (PreparedRadauTransport3)
open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open cartesian.stokes3.certificate.patch_pressure
open Navier.Grid3
open Navier.Grid3.FaceTable (Cells axisPosition model)
open Navier.Semantics.PressureBounds (centered)
open Navier.XPatchPressureLaplacianCapture
  (FieldLengths stencil_model residualAt dualAt inverseWord laplacian_coefficients_outward)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open scoped NNReal

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

noncomputable section

def words (inputs : PatchInputs) : XPatchPressure.Words :=
  let patch := inputs.patch
  let y := arrayAt patch.starts ⟨0, by decide⟩
  let z := arrayAt patch.starts ⟨1, by decide⟩
  { negative := match patch.orientation with | .Positive => false | .Negative => true
    plane := ⟨patch.plane.numerator, patch.plane.denominator⟩
    startY := ⟨y.numerator, y.denominator⟩
    startZ := ⟨z.numerator, z.denominator⟩
    spanY := ⟨(ySpan patch).numerator, (ySpan patch).denominator⟩
    spanZ := ⟨(zSpan patch).numerator, (zSpan patch).denominator⟩
    lengthY := (arrayAt inputs.grid.lengths (axisPosition (.Y : Axis3))).bits
    lengthZ := (arrayAt inputs.grid.lengths (axisPosition (.Z : Axis3))).bits }

private def storedAt {n : Nat} (table : Table) (len : table.val.length = n)
    (i : Fin n) (slot : Fin 2) : XPatchPressure.StoredWeight :=
  let row := table.val[i.val]'(by rw [len]; exact i.isLt)
  let value := arrayAt row slot
  ⟨value.lower, value.upper⟩

/-- The outward facts are owed for the same signed table words selected by
the captured row, at their existing native coordinates. -/
def tableWords (inputs : PatchInputs) (fit : TablesFit inputs) : XPatchPressure.Tables inputs.grid.layout :=
  { x := storedAt (retainedTable inputs .X) fit.x
    y := storedAt (retainedTable inputs .Y) fit.y
    z := storedAt (retainedTable inputs .Z) fit.z }

theorem tables_fit_of_admitted {prepared : PreparedRadauTransport3} {obs : PatchTraction3}
    {reference dual : Slice U64} {inputs : PatchInputs}
    (selected : Admitted prepared obs reference dual inputs) : TablesFit inputs := by
  have lengthAt (axis : Axis3) : (retainedTable inputs axis).val.length =
      (component inputs.grid.layout.shape (axisNumber axis)).val := by
    have measured : (retainedTable inputs axis).val.length =
        (arrayAt inputs.shape (axisPosition axis)).val := selected.tableLengths axis
    rw [measured, selected.shape]
    have inside : axisNumber axis < inputs.grid.layout.shape.val.length := by
      rw [inputs.grid.layout.shape.property]
      exact (axisPosition axis).isLt
    unfold component arrayAt
    rw [getElem!_pos inputs.grid.layout.shape.val (axisNumber axis) inside]; rfl
  exact ⟨lengthAt .X, lengthAt .Y, lengthAt .Z⟩

def factors (inputs : PatchInputs) (layout : AdmittedIntegerLayout inputs.grid.layout)
    (cell : Cells inputs.grid.layout) : ℝ × ℝ × ℝ :=
  let grid := inputs.grid.layout
  let xyz := Coordinates.decode grid layout cell
  let w := words inputs
  (XPatchPressure.point (nx grid) w.plane.value xyz.1,
    XPatchPressure.integral (ny grid) w.startY.value w.spanY.value xyz.2.1,
    XPatchPressure.integral (nz grid) w.startZ.value w.spanZ.value xyz.2.2)

theorem factors_outward (inputs : PatchInputs) (tables : TablesFit inputs)
    (layout : AdmittedIntegerLayout inputs.grid.layout)
    (outward : XPatchPressure.TablesEnclose (words inputs) (tableWords inputs tables)) :
    FactorBounds inputs tables layout (factors inputs layout) := by
  intro cell
  let xyz := Coordinates.decode inputs.grid.layout layout cell
  exact ⟨outward.x xyz.1, outward.y xyz.2.1, outward.z xyz.2.2⟩

def meanWeight (inputs : PatchInputs) : ℝ :=
  (words inputs).spanY.value * (words inputs).spanZ.value / inputs.grid.layout.cells.val

theorem mean_fraction (inputs : PatchInputs) (count : inputs.cells = inputs.grid.layout.cells)
    (num : I128) (den : U128) (actual : mean_parts inputs.patch inputs.cells = ok (num, den)) :
    (num.val : ℝ) / den.val = meanWeight inputs := by
  obtain ⟨hn, hd⟩ := mean_parts_exact inputs.patch inputs.cells num den actual
  simp only [hn, hd, meanWeight, words, XPatchPressure.TurnWords.value,
    Int.cast_mul, Int.cast_natCast, Nat.cast_mul, count]
  rw [div_mul_div_comm, div_div]

theorem centered_factor_eq (inputs : PatchInputs) (layout : AdmittedIntegerLayout inputs.grid.layout)
    (cell : Cells inputs.grid.layout) :
    centeredFactor inputs.patch.orientation (tangentProduct inputs.grid) (meanWeight inputs)
      (factors inputs layout cell) = centered (XPatchPressure.signedRow layout (words inputs)) cell := by
  have sign : pressureSign inputs.patch.orientation = -XPatchPressure.orientation (words inputs) := by
    cases same : inputs.patch.orientation <;> norm_num [pressureSign, words, XPatchPressure.orientation, same]
  rw [centered_weight, centeredFactor, sign]
  change XPatchPressure.lengthProduct (words inputs) * _ = _
  unfold factors meanWeight
  ring

/-- The captured scan encloses the two actual squared pressure operands. The
mean interval must enclose the exact captured rational fraction. -/
theorem scan_operands (prepared : PreparedRadauTransport3) (obs : PatchTraction3)
    (reference dual : Slice U64) (inputs : PatchInputs)
    (selected : Admitted prepared obs reference dual inputs)
    (layout : AdmittedIntegerLayout inputs.grid.layout)
    (outward : XPatchPressure.TablesEnclose (words inputs) (tableWords inputs (tables_fit_of_admitted selected)))
    (coefficients : Array Enclosure 3#usize)
    (coeffCall : NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.patch_pressure.laplacian_coefficients
      prepared = ok (.Ok coefficients))
    (inverse : Axis3 → ℝ≥0)
    (inverseWords : ∀ axis, (inverse axis : ℝ) =
      rationalWord (inverseWord prepared.candidate.velocity.operator axis))
    (area mean : Enclosure) (areaCall : tangent_area inputs.grid = ok (.Ok area))
    (num : I128) (den : U128)
    (meanParts : mean_parts inputs.patch inputs.cells = ok (num, den))
    (meanRep : RepresentsReal mean ((num.val : ℝ) / den.val))
    (budget after : Stokes3Budget) (out : Array Enclosure 2#usize)
    (actual : squared_sums inputs coefficients area mean budget = ok (.Ok out, after)) :
    let laplace := (model inputs.grid.layout layout inverse).laplacian
    let pError := fun i => (residualAt selected.fields i : ℝ)
    let w := fun i => (dualAt selected.fields i : ℝ)
    let row := centered (XPatchPressure.signedRow layout (words inputs))
    UpperPair out (∑ i, (row i - laplace w i) ^ 2) (∑ i, laplace pError i ^ 2) := by
  let c := fun axis => rationalWord (inverseWord prepared.candidate.velocity.operator axis) ^ 2
  have cRep : CoefficientBounds coefficients c := by
    obtain ⟨x, y, z, same, xn, yn, zn⟩ := laplacian_coefficients_outward prepared coefficients coeffCall
    exact ⟨x, y, z, same, xn.2, yn.2, zn.2⟩
  have cSq : ∀ axis, (c axis : ℝ) = (inverse axis : ℝ) ^ 2 := by
    intro axis
    simp only [c, Rat.cast_pow, inverseWords]
  have meanValue : RepresentsReal mean (meanWeight inputs) := by
    simpa only [mean_fraction inputs selected.cells num den meanParts] using meanRep
  let tables := tables_fit_of_admitted selected
  have bounds := scan_real inputs selected.cells tables layout selected.fields coefficients c cRep
    (factors inputs layout) (factors_outward inputs tables layout outward)
    area mean (tangentProduct inputs.grid) (meanWeight inputs) (tangent_area_real _ _ areaCall)
    meanValue budget after out actual
  simp only [stencil_model _ _ _ inverse cSq, centered_factor_eq] at bounds
  let same : inputs.cells.val = inputs.grid.layout.cells.val := congrArg UScalar.val selected.cells
  have cursor (i : Fin inputs.cells.val) : layoutCell inputs selected.cells i = Fin.cast same i := rfl
  have sum_cast (f : Cells inputs.grid.layout → ℝ) :
      (∑ i, f (layoutCell inputs selected.cells i)) = ∑ cell, f cell := by
    exact Fintype.sum_equiv (finCongr same) _ _ (fun i => congrArg f (cursor i))
  let m := model inputs.grid.layout layout inverse
  let e := fun cell => (centered (XPatchPressure.signedRow layout (words inputs)) cell -
    m.laplacian (fun i => (dualAt selected.fields i : ℝ)) cell) ^ 2
  let p := fun cell => (m.laplacian (fun i => (residualAt selected.fields i : ℝ)) cell) ^ 2
  change UpperPair out (∑ i, e (layoutCell inputs selected.cells i))
    (∑ i, p (layoutCell inputs selected.cells i)) at bounds
  rw [sum_cast e, sum_cast p] at bounds
  exact bounds

end

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.scan_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.scan_operands
