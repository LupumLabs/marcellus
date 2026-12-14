import Navier.XPatchNormalSampleCapture.Types
import Navier.Grid3.XPatchNormalSample

/-! Original geometry, diagonal samples and slot-zero weights of the
retained public observation. These definitions use the observation itself. -/

open Aeneas Aeneas.Std
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch (PatchTraction3)

set_option autoImplicit false

namespace Navier.XPatchNormalSampleCapture

open NavierGrid3Source.cartesian.grid3 (Axis3)

/-- The observation borrows the candidate and retains one normal column row
for each cell of the admitted source layout. -/
structure ObservationFits (p : PreparedRadauTransport3) (obs : PatchTraction3) : Prop where
  frame : obs.frame = p.candidate
  axis : obs.patch.axis = Axis3.X
  samples : obs.samples.val.length = (sourceLayout p).cells.val

def sampleWords (p : PreparedRadauTransport3) (obs : PatchTraction3)
    (fits : ObservationFits p obs) (cell : Cells (sourceLayout p)) : U64 :=
  let column := obs.samples.val[cell.val]'(by rw [fits.samples]; exact cell.isLt)
  column.val[0]'(by simp)

end Navier.XPatchNormalSampleCapture

namespace Navier.XPatchNormalSampleBoundCapture.Push

private def arrayAt {T : Type} {n : Usize} (array : Array T n) (index : Fin n.val) : T :=
  array.val[index.val]'(by rw [array.property]; exact index.isLt)

private abbrev xSlot : Fin (3#usize).val := ⟨(0#usize).val, by decide⟩
private abbrev ySlot : Fin (3#usize).val := ⟨(1#usize).val, by decide⟩
private abbrev zSlot : Fin (3#usize).val := ⟨(2#usize).val, by decide⟩

/-- Each retained directional table covers the complete admitted axis. -/
structure TablesFit (p : PreparedRadauTransport3) (obs : PatchTraction3) : Prop where
  x : (arrayAt obs.tables xSlot).val.length = nx (sourceLayout p)
  y : (arrayAt obs.tables ySlot).val.length = ny (sourceLayout p)
  z : (arrayAt obs.tables zSlot).val.length = nz (sourceLayout p)

end Navier.XPatchNormalSampleBoundCapture.Push

namespace Navier.XPatchNormalSampleBoundCapture.Geometry

open NavierXPatchNormalSampleCapture (F64)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.weights (PatchWeight3)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Push (TablesFit)

noncomputable section

private def arrayAt {T : Type} {n : Usize} (array : Array T n) (index : Fin n.val) : T :=
  array.val[index.val]'(by rw [array.property]; exact index.isLt)

private abbrev xSlot : Fin (3#usize).val := ⟨0, by decide⟩
private abbrev ySlot : Fin (3#usize).val := ⟨1, by decide⟩
private abbrev zSlot : Fin (3#usize).val := ⟨2, by decide⟩
private abbrev firstSlot : Fin (2#usize).val := ⟨0, by decide⟩
private abbrev secondSlot : Fin (2#usize).val := ⟨1, by decide⟩

/-- Use the retained X patch's orientation and original turn words. -/
def geometry (obs : PatchTraction3) : XPatchRadauPressure.PatchGeometry :=
  let patch := obs.patch
  let startY := arrayAt patch.starts firstSlot
  let startZ := arrayAt patch.starts secondSlot
  let spanY := arrayAt patch.spans firstSlot
  let spanZ := arrayAt patch.spans secondSlot
  { negative := match patch.orientation with
      | .Positive => false
      | .Negative => true
    plane := ⟨patch.plane.numerator, patch.plane.denominator⟩
    startY := ⟨startY.numerator, startY.denominator⟩
    startZ := ⟨startZ.numerator, startZ.denominator⟩
    spanY := ⟨spanY.numerator, spanY.denominator⟩
    spanZ := ⟨spanZ.numerator, spanZ.denominator⟩ }

def tangentY (obs : PatchTraction3) : F64 :=
  arrayAt obs.frame.velocity.operator.grid.lengths ySlot

def tangentZ (obs : PatchTraction3) : F64 :=
  arrayAt obs.frame.velocity.operator.grid.lengths zSlot

theorem tangent_words (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) :
    ((geometry obs).words p).lengthY = (tangentY obs).bits ∧
      ((geometry obs).words p).lengthZ = (tangentZ obs).bits := by
  simp only [tangentY, tangentZ, fits.frame, inputs.endpointOperator]
  exact ⟨rfl, rfl⟩

private def stored (word : PatchWeight3) : XPatchPressure.StoredWeight :=
  ⟨word.lower, word.upper⟩

private def storedAt {n : Nat}
    (table : alloc.vec.Vec (Array PatchWeight3 2#usize)) (shape : table.val.length = n)
    (coordinate : Fin n) (slot : Fin 2) : XPatchPressure.StoredWeight :=
  stored (arrayAt (table.val[coordinate.val]'(by rw [shape]; exact coordinate.isLt)) slot)

/-- Every endpoint here is read from the retained observation's native table. -/
def tables (p : PreparedRadauTransport3) (obs : PatchTraction3) (fit : TablesFit p obs) :
    XPatchPressure.Tables (sourceLayout p) :=
  { x := storedAt (arrayAt obs.tables xSlot) fit.x
    y := storedAt (arrayAt obs.tables ySlot) fit.y
    z := storedAt (arrayAt obs.tables zSlot) fit.z }

/-- Outward contact of the actual stored tables with the same retained patch. -/
structure OutwardTables (p : PreparedRadauTransport3) (obs : PatchTraction3) : Prop where
  fits : TablesFit p obs
  enclosure : XPatchPressure.TablesEnclose ((geometry obs).words p) (tables p obs fits)

/-- A supplied bound applies to the same signed sample words as this X patch. -/
def SignedSampleBound (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (radius : ℝ) : Prop :=
  ∀ fits : ObservationFits p obs,
    |XPatchRadauPressure.sampleDefect p inputs (geometry obs) (sampleWords p obs fits)
      (XPatchNormalSample.viscousX p inputs)| ≤ radius

end
end Navier.XPatchNormalSampleBoundCapture.Geometry
