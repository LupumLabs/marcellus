import Navier.XPatchCallerAssemblyCapture.TableBudget

/-! Conditional X-patch assembly with the actual planner response, exact
reservation requests and empty vector contents. Native planner
correspondence and physical capacity are separate obligations. The
weight models supply forward effects, and their backward law preserves
the final forward budget. The reducer borrows the prepared arrays. -/

namespace Navier.XPatchCallerAssemblyCapture

open Aeneas Aeneas.Std Result WP
open NavierXPatchCallerAssemblyCapture
open cartesian.grid3 (Axis3 Grid3)
open cartesian.stokes3 (Stokes3Budget StokesFrame3)
open cartesian.stokes3.stress (StaggeredStress3)
open cartesian.stokes3.stress.patch
  (PatchTraction3 PatchTraction3Limits PeriodicPatch3 PatchTraction3Error allocate prepare_tables prepare_cells)
open cartesian.stokes3.stress.patch.arithmetic (Integer)
open cartesian.stokes3.stress.patch.reduction (PreparedPatch)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open NavierXPatchCallerCapture (StressRead)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false

noncomputable section

abbrev SampleRow := Std.Array U64 3#usize
abbrev Samples := alloc.vec.Vec SampleRow

private abbrev gridOf (stress : StaggeredStress3) : Grid3 := stress.frame.velocity.operator.grid

private def arrayAt {T : Type} {n : Usize} (values : Std.Array T n) (index : Fin n.val) : T :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

private theorem array_read {T : Type} {n : Usize} (values : Std.Array T n) (index : Usize)
    (inside : index.val < n.val) :
    Std.Array.index_usize values index = ok (arrayAt values ⟨index.val, inside⟩) := by
  have bound : index.val < values.length := by rw [Std.Array.length, values.property]; exact inside
  obtain ⟨_, called, read⟩ := spec_imp_exists (Std.Array.index_usize_spec _ _ bound)
  simpa only [arrayAt, read] using called

private abbrev slot0 : Fin (3#usize).val := ⟨0, by decide⟩
private abbrev slot1 : Fin (3#usize).val := ⟨1, by decide⟩
private abbrev slot2 : Fin (3#usize).val := ⟨2, by decide⟩

private def xTangents : Std.Array Usize 2#usize := Std.Array.make 2#usize [1#usize, 2#usize]

private theorem array_zero {T : Type} (values : Std.Array T 3#usize) :
    Std.Array.index_usize values 0#usize = ok (arrayAt values slot0) :=
  array_read values 0#usize (by decide)

private theorem array_one {T : Type} (values : Std.Array T 3#usize) :
    Std.Array.index_usize values 1#usize = ok (arrayAt values slot1) :=
  array_read values 1#usize (by decide)

private theorem array_two {T : Type} (values : Std.Array T 3#usize) :
    Std.Array.index_usize values 2#usize = ok (arrayAt values slot2) :=
  array_read values 2#usize (by decide)

private theorem x_tangent_y : Std.Array.index_usize xTangents 0#usize = ok 1#usize := rfl

private theorem x_tangent_z : Std.Array.index_usize xTangents 1#usize = ok 2#usize := rfl

private theorem index_of_x (patch : PeriodicPatch3) (axis : patch.axis = NavierGrid3Source.cartesian.grid3.Axis3.X) :
    cartesian.grid3.Axis3.index patch.axis = ok 0#usize := by rw [axis]; rfl

private theorem tangents_of_x (patch : PeriodicPatch3) (axis : patch.axis = NavierGrid3Source.cartesian.grid3.Axis3.X) :
    cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.tangents patch = ok xTangents := by
  unfold cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.tangents
  have plus (x : Usize) : 0#usize + x = ok x := by
    obtain ⟨out, called, value⟩ := spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := x) (by scalar_tac))
    have same : out = x := UScalar.eq_of_val_eq (by simpa using value)
    exact same ▸ called
  have rem (x : Usize) (small : x.val < (3#usize).val) : x % 3#usize = ok x := by
    obtain ⟨out, called, value⟩ := spec_imp_exists (Usize.rem_spec x (y := 3#usize) (by decide))
    have same : out = x := UScalar.eq_of_val_eq (value.trans (Nat.mod_eq_of_lt small))
    exact same ▸ called
  simp only [index_of_x patch axis, bind_tc_ok, plus, rem 1#usize (by decide), rem 2#usize (by decide), xTangents]

/-- The actual reducer view of the same returned X observation. Its pressure
is the register returned by sample preparation. -/
def reductionInput (stress : StaggeredStress3) (patch : PeriodicPatch3)
    (pressure : Integer) (out : PatchTraction3) : PreparedPatch :=
  let grid := gridOf stress
  { grid, patch, pressure
    lengths := Std.Array.make 2#usize [(arrayAt grid.lengths slot1).bits, (arrayAt grid.lengths slot2).bits]
    samples := alloc.vec.Vec.deref out.samples
    tables := Std.Array.make 3#usize
      [alloc.vec.Vec.deref (arrayAt out.tables slot0), alloc.vec.Vec.deref (arrayAt out.tables slot1),
       alloc.vec.Vec.deref (arrayAt out.tables slot2)] }

private theorem allocate_empty [NavierSource.ProgramOperations] (T : Type) (count : Usize)
    (result : alloc.vec.Vec T) (actual : allocate T count = ok (.Ok result)) : result.val = [] := by
  simp only [allocate, alloc.vec.Vec.try_reserve_exact, NavierSource.alloc.vec.Vec.try_reserve_exact,
    bind_assoc_eq, bind_tc_ok] at actual
  obtain ⟨reserved, _, returned⟩ :=
    bind_success (NavierSource.ProgramOperations.reserve (alloc.vec.Vec.new T) count) _ _ actual
  cases reserved with
  | Err refusal => cases returned
  | Ok allow =>
    cases allow
    have same : alloc.vec.Vec.new T = result := core.result.Result.Ok.inj (Result.ok.inj returned)
    rw [← same]

/-- Each recorded call and view comes from the same successful public result. -/
structure Publication [NavierSource.ProgramOperations]
    (plan : PlanCall) (point : PointCall) (integral : IntegralCall) (normal shear : StressRead)
    (stress : StaggeredStress3) (patch : PeriodicPatch3) (limits : PatchTraction3Limits)
    (budget : Stokes3Budget) (out : PatchTraction3) (after : Stokes3Budget) where
  polled : Stokes3Budget
  afterTables : Stokes3Budget
  afterSamples : Stokes3Budget
  pressure : Integer
  plannedModes : U64
  plannedCalls : U64
  reserveX : Table
  reserveY : Table
  reserveZ : Table
  reserveSamples : Samples
  frame : out.frame = stress.frame
  geometry : out.patch = patch
  poll : cartesian.stokes3.Stokes3Budget.charge budget 0#usize = ok (.Ok (), polled)
  plannerResponse : plan (gridOf stress).layout.shape (gridOf stress).layout.cells patch limits =
    ok (.Ok (out.cost.workspace_bytes, out.cost.weight_rows, plannedModes, plannedCalls))
  /-- Requests use the native axis sizes. Vector contents are recorded separately. -/
  xReservation : allocate TableRow (arrayAt (gridOf stress).layout.shape slot0) = ok (.Ok reserveX)
  yReservation : allocate TableRow (arrayAt (gridOf stress).layout.shape slot1) = ok (.Ok reserveY)
  zReservation : allocate TableRow (arrayAt (gridOf stress).layout.shape slot2) = ok (.Ok reserveZ)
  tablesStartEmpty : reserveX.val = [] ∧ reserveY.val = [] ∧ reserveZ.val = []
  tablePreparation : prepare_tables point integral (gridOf stress).layout.shape 0#usize xTangents
    patch (Std.Array.make 3#usize [reserveX,reserveY,reserveZ]) polled =
      ok (.Ok (out.cost.mode_terms, out.cost.phase_evaluations), out.tables, afterTables)
  /-- The sample pass receives the final forward budget of the actual Z traversal. -/
  tableScan : XTableScan point integral (gridOf stress).layout.shape patch reserveX reserveY reserveZ
    polled afterTables (out.cost.mode_terms, out.cost.phase_evaluations) out.tables
  sampleReservation : allocate SampleRow (gridOf stress).layout.cells = ok (.Ok reserveSamples)
  sampleStartsEmpty : reserveSamples.val = []
  samplePreparation : prepare_cells normal shear stress 0#usize (gridOf stress).layout.cells
    reserveSamples afterTables = ok (.Ok pressure, out.samples, afterSamples)
  evaluation : PreparedPatch.evaluate (reductionInput stress patch pressure out) afterSamples =
    ok (.Ok out.components, after)
  sampleRows : 2#u64 * (UScalar.cast .U64 (gridOf stress).layout.cells) = ok out.cost.sample_rows
  pressureRows : out.cost.pressure_rows = UScalar.cast .U64 (gridOf stress).layout.cells
  reductionRows : 3#u64 * (UScalar.cast .U64 (gridOf stress).layout.cells) = ok out.cost.reduction_rows
  integerDivisions : out.cost.integer_divisions = 8#u64
  spent : NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.remaining polled -
      NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.remaining after = ok out.cost.operations

/-- Recover the reducer arguments, prepared data and published frame from
the successful emitted assembly under the supplied planner, reservation,
stress and weight models. Successful weight callbacks preserve the final
forward table budget that enters sample preparation. -/
theorem publishes_x [NavierSource.ProgramOperations]
    (plan : PlanCall) (point : PointCall) (integral : IntegralCall) (normal shear : StressRead)
    (weightBudgets : WeightBudgetLaws point integral)
    (stress : StaggeredStress3) (patch : PeriodicPatch3) (limits : PatchTraction3Limits)
    (axis : patch.axis = NavierGrid3Source.cartesian.grid3.Axis3.X)
    (budget after : Stokes3Budget) (out : PatchTraction3)
    (actual : cartesian.stokes3.stress.patch.StaggeredStress3.patch_traction plan point integral normal shear
      stress patch limits budget = ok (.Ok out, after)) :
    Nonempty (Publication plan point integral normal shear stress patch limits budget out after) := by
  unfold cartesian.stokes3.stress.patch.StaggeredStress3.patch_traction at actual
  obtain ⟨⟨pollStatus, polled⟩, observed, next⟩ :=
    bind_success (cartesian.stokes3.Stokes3Budget.charge budget 0#usize) _ _ actual
  cases pollStatus
  case Err reason => cases next
  rename_i slot
  cases slot
  have owner : cartesian.stokes3.stress.StaggeredStress3.impl.frame stress = ok stress.frame := rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, owner,
    cartesian.stokes3.Stokes3Budget.remaining, cartesian.stokes3.StokesFrame3.impl.velocity,
    cartesian.stokes3.FaceVelocity3.impl.operator, cartesian.stokes3.PeriodicStokes3.impl.grid,
    cartesian.grid3.Grid3.shape, cartesian.grid3.layout.Layout3.impl.shape,
    cartesian.grid3.Grid3.cells, cartesian.grid3.layout.Layout3.impl.cells] at next
  let grid := gridOf stress
  obtain ⟨planStatus, planned, next⟩ := bind_success (plan grid.layout.shape grid.layout.cells patch limits) _ _ next
  cases planStatus
  case Err reason => cases next
  rename_i counts
  rcases counts with ⟨workspace, rows, plannedModes, plannedCalls⟩
  simp only [bind_tc_ok, index_of_x patch axis,
    tangents_of_x patch axis, cartesian.grid3.Grid3.impl.lengths, x_tangent_y, x_tangent_z,
    array_zero, array_one, array_two, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits] at next
  obtain ⟨xStatus, reservedX, next⟩ := bind_success (allocate TableRow (arrayAt grid.layout.shape slot0)) _ _ next
  cases xStatus
  case Err reason => cases next
  rename_i tableX
  obtain ⟨yStatus, reservedY, next⟩ := bind_success (allocate TableRow (arrayAt grid.layout.shape slot1)) _ _ next
  cases yStatus
  case Err reason => cases next
  rename_i tableY
  obtain ⟨zStatus, reservedZ, next⟩ := bind_success (allocate TableRow (arrayAt grid.layout.shape slot2)) _ _ next
  cases zStatus
  case Err reason => cases next
  rename_i tableZ
  obtain ⟨⟨tableStatus, tables, afterTables⟩, filled, next⟩ := bind_success
    (prepare_tables point integral grid.layout.shape 0#usize xTangents patch
      (Std.Array.make 3#usize [tableX, tableY, tableZ]) polled) _ _ next
  cases tableStatus
  case Err reason => cases next
  rename_i counts
  obtain ⟨modes, calls⟩ := counts
  obtain ⟨tableScan⟩ := prepare_x_tables_scan point integral weightBudgets grid.layout.shape patch
    tableX tableY tableZ polled afterTables (modes, calls) tables filled
  obtain ⟨sampleStatus, reservedSamples, next⟩ := bind_success (allocate SampleRow grid.layout.cells) _ _ next
  cases sampleStatus
  case Err reason => cases next
  rename_i initial
  obtain ⟨⟨pressureStatus, samples, afterSamples⟩, prepared, next⟩ :=
    bind_success (prepare_cells normal shear stress 0#usize grid.layout.cells initial afterTables) _ _ next
  cases pressureStatus
  case Err reason => cases next
  rename_i pressure
  let reducer : PreparedPatch :=
    { grid, patch, pressure
      lengths := Std.Array.make 2#usize [(arrayAt grid.lengths slot1).bits, (arrayAt grid.lengths slot2).bits]
      samples := alloc.vec.Vec.deref samples
      tables := Std.Array.make 3#usize
        [alloc.vec.Vec.deref (arrayAt tables slot0), alloc.vec.Vec.deref (arrayAt tables slot1),
         alloc.vec.Vec.deref (arrayAt tables slot2)] }
  obtain ⟨⟨result, afterReduction⟩, evaluated, next⟩ :=
    bind_success (PreparedPatch.evaluate reducer afterSamples) _ _ next
  cases result
  case Err reason => cases next
  rename_i components
  let first := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.remaining polled
  let last := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.remaining afterReduction
  change (do
    let count1 ← lift (UScalar.cast .U64 grid.layout.cells)
    let sampleRows ← 2#u64 * count1
    let pressureRows ← lift (UScalar.cast .U64 grid.layout.cells)
    let count2 ← lift (UScalar.cast .U64 grid.layout.cells)
    let reductionRows ← 3#u64 * count2
    let operations ← first - last
    ok ((core.result.Result.Ok ({
      frame := stress.frame, patch, samples, tables, components
      cost := { workspace_bytes := workspace, weight_rows := rows, mode_terms := modes, phase_evaluations := calls
                sample_rows := sampleRows, pressure_rows := pressureRows, reduction_rows := reductionRows
                integer_divisions := 8#u64, operations } } : PatchTraction3) :
      core.result.Result PatchTraction3 PatchTraction3Error), afterReduction)) =
      ok (.Ok out, after) at next
  obtain ⟨count1, cast1, next⟩ := bind_success (lift (UScalar.cast .U64 grid.layout.cells)) _ _ next
  obtain ⟨sampleRows, scaled1, next⟩ := bind_success (2#u64 * count1) _ _ next
  obtain ⟨pressureRows, castPressure, next⟩ := bind_success (lift (UScalar.cast .U64 grid.layout.cells)) _ _ next
  obtain ⟨count2, cast2, next⟩ := bind_success (lift (UScalar.cast .U64 grid.layout.cells)) _ _ next
  obtain ⟨reductionRows, scaled2, next⟩ := bind_success (3#u64 * count2) _ _ next
  obtain ⟨operations, difference, next⟩ := bind_success (first - last) _ _ next
  let published : PatchTraction3 :=
    { frame := stress.frame, patch, samples, tables, components
      cost := { workspace_bytes := workspace, weight_rows := rows, mode_terms := modes, phase_evaluations := calls
                sample_rows := sampleRows, pressure_rows := pressureRows, reduction_rows := reductionRows
                integer_divisions := 8#u64, operations } }
  change ok (core.result.Result.Ok published, afterReduction) = ok (.Ok out, after) at next
  have equal := Result.ok.inj next
  have sameOut := core.result.Result.Ok.inj (congrArg Prod.fst equal)
  have sameAfter : afterReduction = after := congrArg Prod.snd equal
  rw [← sameOut, ← sameAfter]
  have count1_value : (UScalar.cast .U64 grid.layout.cells) = count1 := Result.ok.inj cast1
  have count2_value : (UScalar.cast .U64 grid.layout.cells) = count2 := Result.ok.inj cast2
  have pressure_value : pressureRows = (UScalar.cast .U64 grid.layout.cells) := (Result.ok.inj castPressure).symm
  exact ⟨{ polled, afterTables, afterSamples, pressure, plannedModes, plannedCalls
           reserveX := tableX, reserveY := tableY, reserveZ := tableZ, reserveSamples := initial
           frame := rfl, geometry := rfl, poll := observed, plannerResponse := planned
           xReservation := reservedX, yReservation := reservedY, zReservation := reservedZ
           tablesStartEmpty := ⟨allocate_empty _ _ _ reservedX, allocate_empty _ _ _ reservedY,
             allocate_empty _ _ _ reservedZ⟩
           tablePreparation := filled, tableScan, sampleReservation := reservedSamples
           sampleStartsEmpty := allocate_empty _ _ _ reservedSamples, samplePreparation := prepared
           evaluation := evaluated
           sampleRows := count1_value.symm ▸ scaled1, pressureRows := pressure_value
           reductionRows := count2_value.symm ▸ scaled2, integerDivisions := rfl, spent := difference }⟩

end
end Navier.XPatchCallerAssemblyCapture

/-- info: 'Navier.XPatchCallerAssemblyCapture.publishes_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.publishes_x
