import Navier.XPatchPressureScanCapture.Funs
import Navier.XPatchPressureLaplacianCapture.Stencil
import Navier.Grid3.Coordinates

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureScanCapture
open cartesian.grid3
open cartesian.stokes3
open cartesian.stokes3.radau (PreparedRadauTransport3)
open cartesian.stokes3.stress.patch (PatchTraction3 PeriodicPatch3)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open cartesian.stokes3.certificate.patch_pressure
open Navier.Grid3.FaceTable (axisPosition wordOfFin wordOfFin_val)
open Navier.XPatchPressureLaplacianCapture (FieldLengths)

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev Table := Slice (Array PatchWeight3 2#usize)

def arrayAt {T : Type} {n : Usize} (array : Array T n) (index : Fin n.val) : T :=
  array.val[index.val]'(by rw [array.property]; exact index.isLt)

def tableAt (obs : PatchTraction3) (axis : Axis3) : Table :=
  alloc.vec.Vec.deref (arrayAt obs.tables (axisPosition axis))

def retainedTable (inputs : PatchInputs) (axis : Axis3) : Table :=
  arrayAt inputs.tables (axisPosition axis)

private def layoutShape (inputs : PatchInputs) (axis : Axis3) : Usize :=
  arrayAt inputs.shape (axisPosition axis)

theorem arrayAt_call {T : Type} {n : Usize} (array : Array T n) (index : Fin n.val) :
    Array.index_usize array (wordOfFin n index) = ok (arrayAt array index) := by
  obtain ⟨returned, actual, value⟩ := spec_imp_exists
    (Array.index_usize_spec array (wordOfFin n index)
      (by simpa only [Array.length, array.property, wordOfFin_val] using index.isLt))
  simpa only [value, wordOfFin_val, arrayAt] using actual

private theorem slot_call (axis : Axis3) :
    Axis3.index axis = ok (wordOfFin 3#usize (axisPosition axis)) := by
  cases axis <;> rfl

private def otherAxis : Axis3 → Bool
  | .X => false
  | .Y | .Z => true

private theorem axis_tag (axis : Axis3) : (read_discriminant axis : Isize) =
    match axis with | .X => 0#isize | .Y => 1#isize | .Z => 2#isize := by
  cases axis <;> rfl

private theorem axis_ne (axis : Axis3) :
    core.cmp.PartialEq.ne.trait_default Axis3.Insts.CoreCmpPartialEqAxis3 axis .X =
      ok (otherAxis axis) := by
  cases axis <;> simp [otherAxis, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, Axis3.Insts.CoreCmpPartialEqAxis3.eq, axis_tag]

private theorem only_x (axis : Axis3) (normal : otherAxis axis = false) : axis = .X := by
  cases axis <;> simp_all [otherAxis]

private theorem table_call (obs : PatchTraction3) (axis : Axis3) :
    PatchTraction3.axis_weights obs axis = ok (tableAt obs axis) := by
  unfold PatchTraction3.axis_weights tableAt
  simp only [slot_call, bind_tc_ok, arrayAt_call]

private theorem slice_len_val {T : Type} (slice : Slice T) :
    (Slice.len slice).val = slice.val.length := rfl

private theorem check_field_ok (field : Field) (got expected : Usize) (h : got = expected) :
    check_field field got expected = ok (.Ok ()) := by
  simp [check_field, h]

private theorem check_field_err (field : Field) (got expected : Usize) (h : got ≠ expected) :
    check_field field got expected = ok (.Err (.FieldLength field got expected)) := by
  simp [check_field, h]

private theorem check_table_ok (axis : Axis3) (got expected : Usize) (h : got = expected) :
    check_table axis got expected = ok (.Ok ()) := by
  simp [check_table, h]

private theorem check_table_err (axis : Axis3) (got expected : Usize) (h : got ≠ expected) :
    check_table axis got expected = ok (.Err (.TableLength axis got expected)) := by
  simp [check_table, h]

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

/-- The exact shared arrays returned by the native admission. -/
structure Admitted (p : PreparedRadauTransport3) (obs : PatchTraction3)
    (reference dual : Slice U64) (inputs : PatchInputs) : Prop where
  grid : inputs.grid = p.candidate.velocity.operator.grid
  cells : inputs.cells = inputs.grid.layout.cells
  shape : inputs.shape = inputs.grid.layout.shape
  patch : inputs.patch = obs.patch
  xNormal : obs.patch.axis = .X
  endpoint : inputs.fields.endpoint = alloc.vec.Vec.deref p.candidate.pressure.values
  referenceStored : inputs.fields.reference = reference
  dualStored : inputs.fields.dual = dual
  fields : FieldLengths inputs.grid inputs.fields
  tables : ∀ axis, retainedTable inputs axis = tableAt obs axis
  tableLengths : ∀ axis, (retainedTable inputs axis).val.length = (layoutShape inputs axis).val

/-- Successful actual admission selects the original fields and validates the
three field lengths followed by the three retained table lengths. -/
theorem admit_retains (prepared : PreparedRadauTransport3) (obs : PatchTraction3)
    (reference dual : Slice U64) (inputs : PatchInputs)
    (actual : admit prepared obs reference dual = ok (.Ok inputs)) :
    Admitted prepared obs reference dual inputs := by
  let grid := prepared.candidate.velocity.operator.grid
  let endpoint := alloc.vec.Vec.deref prepared.candidate.pressure.values
  let tx := tableAt obs .X
  let ty := tableAt obs .Y
  let tz := tableAt obs .Z
  have cells : Grid3.cells grid = ok grid.layout.cells := rfl
  have shape : Grid3.shape grid = ok grid.layout.shape := rfl
  have gridCall : PeriodicStokes3.impl.grid prepared.candidate.velocity.operator = ok grid := rfl
  have endpointCall : KinematicPressure3.as_slice prepared.candidate.pressure = ok endpoint := rfl
  have txCall : PatchTraction3.axis_weights obs .X = ok tx := table_call _ _
  have tyCall : PatchTraction3.axis_weights obs .Y = ok ty := table_call _ _
  have tzCall : PatchTraction3.axis_weights obs .Z = ok tz := table_call _ _
  unfold admit at actual
  simp only [PatchTraction3.impl.patch, stress.patch.geometry.PeriodicPatch3.axis,
    bind_tc_ok, axis_ne] at actual
  by_cases normal : otherAxis obs.patch.axis = false
  · have xNormal : obs.patch.axis = .X := only_x _ normal
    simp only [normal, Bool.false_eq_true, if_false,
      PreparedRadauTransport3.impl.candidate, StokesFrame3.impl.velocity,
      FaceVelocity3.impl.operator, gridCall, cells, shape, StokesFrame3.impl.pressure,
      endpointCall, bind_tc_ok] at actual
    by_cases hp : Slice.len endpoint = grid.layout.cells
    case neg =>
      rw [check_field_err _ _ _ hp] at actual
      cases actual
    simp only [check_field_ok _ _ _ hp, bind_tc_ok, branch_ok] at actual
    by_cases hr : Slice.len reference = grid.layout.cells
    case neg =>
      rw [check_field_err _ _ _ hr] at actual
      cases actual
    simp only [check_field_ok _ _ _ hr, bind_tc_ok, branch_ok] at actual
    by_cases hw : Slice.len dual = grid.layout.cells
    case neg =>
      rw [check_field_err _ _ _ hw] at actual
      cases actual
    simp only [check_field_ok _ _ _ hw, bind_tc_ok, branch_ok] at actual
    have xt : Array.index_usize grid.layout.shape 0#usize =
        ok (arrayAt grid.layout.shape (axisPosition Axis3.X)) :=
      arrayAt_call grid.layout.shape (axisPosition Axis3.X)
    have yt : Array.index_usize grid.layout.shape 1#usize =
        ok (arrayAt grid.layout.shape (axisPosition Axis3.Y)) :=
      arrayAt_call grid.layout.shape (axisPosition Axis3.Y)
    have zt : Array.index_usize grid.layout.shape 2#usize =
        ok (arrayAt grid.layout.shape (axisPosition Axis3.Z)) :=
      arrayAt_call grid.layout.shape (axisPosition Axis3.Z)
    simp only [txCall, tyCall, tzCall, xt, yt, zt, bind_tc_ok] at actual
    by_cases hx : Slice.len tx = arrayAt grid.layout.shape (axisPosition Axis3.X)
    case neg =>
      rw [check_table_err _ _ _ hx] at actual
      cases actual
    simp only [check_table_ok _ _ _ hx, bind_tc_ok, branch_ok] at actual
    by_cases hy : Slice.len ty = arrayAt grid.layout.shape (axisPosition Axis3.Y)
    case neg =>
      rw [check_table_err _ _ _ hy] at actual
      cases actual
    simp only [check_table_ok _ _ _ hy, bind_tc_ok, branch_ok] at actual
    by_cases hz : Slice.len tz = arrayAt grid.layout.shape (axisPosition Axis3.Z)
    case neg =>
      rw [check_table_err _ _ _ hz] at actual
      cases actual
    simp only [check_table_ok _ _ _ hz, bind_tc_ok, branch_ok] at actual
    have same := core.result.Result.Ok.inj (Result.ok.inj actual)
    subst inputs
    refine ⟨rfl, rfl, rfl, rfl, xNormal, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · exact ⟨congrArg UScalar.val hp, congrArg UScalar.val hr, congrArg UScalar.val hw⟩
    · intro axis
      cases axis <;> rfl
    · intro axis
      cases axis
      · exact congrArg UScalar.val hx
      · exact congrArg UScalar.val hy
      · exact congrArg UScalar.val hz
  · simp only [Bool.eq_true_of_not_eq_false normal, if_true] at actual
    cases actual

/-- After the native same-frame gate, the selected grid is also the grid of the
borrowed observation. The raw pointer observation is the explicit premise. -/
theorem observation_grid {prepared : PreparedRadauTransport3} {obs : PatchTraction3}
    {reference dual : Slice U64} {inputs : PatchInputs}
    (frame : obs.frame = prepared.candidate)
    (selected : Admitted prepared obs reference dual inputs) :
    inputs.grid = obs.frame.velocity.operator.grid := by
  rw [frame]
  exact selected.grid

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.admit_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.admit_retains
