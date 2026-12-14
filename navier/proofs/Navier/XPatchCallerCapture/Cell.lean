import Navier.XPatchCallerCapture.Funs
import Navier.Grid3.FaceTable
import Navier.PeriodicPatchTractionSource.PressureSum

/-! Successful one-cell preparation on the actual borrowed frame. The two
native stress operations are explicit producer parameters. Pressure decoding
and accumulation use the checked integer operations. -/

namespace Navier.XPatchCallerCapture

open Aeneas Aeneas.Std Result WP
open Navier.Grid3 FaceTable
open NavierXPatchCallerCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress (StaggeredStress3)
open cartesian.stokes3.stress.patch (prepare_cell)
open cartesian.stokes3.stress.patch.arithmetic (Integer)
open Navier.PeriodicPatchTractionSource
open SharedArithmetic (bind_success intDenote)

set_option autoImplicit false

noncomputable section

abbrev Columns := alloc.vec.Vec (Std.Array U64 3#usize)

abbrev ownerLayout (stress : StaggeredStress3) := stress.frame.velocity.operator.grid.layout

private def pressureAt (stress : StaggeredStress3)
    (length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val)
    (cell : Cells (ownerLayout stress)) : F64 :=
  stress.frame.pressure.values.val[cell.val]'(by rw [length]; exact cell.isLt)

/-- The original pressure word, independent of the rounded normal sample. -/
def pressureWord (stress : StaggeredStress3)
    (length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val)
    (cell : Cells (ownerLayout stress)) : U64 := (pressureAt stress length cell).bits

private theorem pressure_read (stress : StaggeredStress3)
    (length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val)
    (cell : Cells (ownerLayout stress)) :
    Slice.index_usize (alloc.vec.Vec.deref stress.frame.pressure.values)
      (wordOfFin (ownerLayout stress).cells cell) = ok (pressureAt stress length cell) := by
  have inside : (wordOfFin (ownerLayout stress).cells cell).val <
      (alloc.vec.Vec.deref stress.frame.pressure.values).length := by
    simpa only [wordOfFin_val, Slice.length, alloc.vec.Vec.deref, length] using cell.isLt
  obtain ⟨read, called, same⟩ := spec_imp_exists (Slice.index_usize_spec _ _ inside)
  simpa only [pressureAt, same, wordOfFin_val, alloc.vec.Vec.deref] using called

private def arrayItem {T : Type} (values : Std.Array T 3#usize) (slot : Fin 3) : T :=
  values.val[slot.val]'(by rw [values.property]; exact slot.isLt)

private theorem array_read {T : Type} (values : Std.Array T 3#usize) (slot : Usize) (within : slot.val < 3) :
    Std.Array.index_usize values slot = ok (arrayItem values ⟨slot.val, within⟩) := by
  have inside : slot.val < values.length := by
    rw [Std.Array.length, values.property]
    exact within
  obtain ⟨read, called, same⟩ := spec_imp_exists (Std.Array.index_usize_spec values slot inside)
  simpa only [arrayItem, same] using called

/-- The emitted X column retains the three native stress words in its original order. -/
def columnWords (normal shear : Std.Array F64 3#usize) : Std.Array U64 3#usize :=
  Std.Array.make 3#usize [(arrayItem normal 0).bits, (arrayItem shear 0).bits, (arrayItem shear 1).bits]

private theorem mapped_column (normal shear : Std.Array F64 3#usize) :
    core.array.Array.map (BuiltinFnMut F64 U64)
      (Std.Array.make 3#usize [arrayItem normal 0, arrayItem shear 0, arrayItem shear 1]) core.f64.F64.to_bits =
        ok (columnWords normal shear) := rfl

private def readColumn (normal shear : Std.Array F64 3#usize) : Result (Std.Array F64 3#usize) := do
  let a ← Std.Array.index_usize normal 0#usize
  let b ← Std.Array.index_usize shear 0#usize
  let c ← Std.Array.index_usize shear 1#usize
  ok (Std.Array.make 3#usize [a, b, c])

private theorem readColumn_ok (normal shear : Std.Array F64 3#usize) :
    readColumn normal shear =
      ok (Std.Array.make 3#usize [arrayItem normal 0, arrayItem shear 0, arrayItem shear 1]) := by
  have normalWord := array_read normal 0#usize (by decide)
  have shearWord0 := array_read shear 0#usize (by decide)
  have shearWord1 := array_read shear 1#usize (by decide)
  simp only [readColumn, normalWord, shearWord0, shearWord1, bind_tc_ok]
  rfl

/-- Exact append and signed pressure update of the emitted X cell, with the
original normal, shear, and pressure charge calls in sequence. -/
theorem prepare_cell_successful (normalCall shearCall : StressRead) (stress : StaggeredStress3)
    (length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val)
    (cell : Cells (ownerLayout stress)) (samples grown : Columns) (prior out : Integer)
    (budget after : Stokes3Budget) (prefixLength : samples.val.length = cell.val)
    (actual : prepare_cell normalCall shearCall stress 0#usize (wordOfFin (ownerLayout stress).cells cell)
      samples prior budget = ok (.Ok out, grown, after)) :
    let cursor := wordOfFin (ownerLayout stress).cells cell
    ∃ (normal shear : Std.Array F64 3#usize) (afterNormal afterShear : Stokes3Budget),
      normalCall stress cursor budget = ok (.Ok normal, afterNormal) ∧
      shearCall stress cursor afterNormal = ok (.Ok shear, afterShear) ∧
      grown.val = samples.val ++ [columnWords normal shear] ∧
      Stokes3Budget.charge afterShear 1#usize = ok (.Ok (), after) ∧
      PressureSum.push prior (pressureWord stress length cell) = ok (.Ok out) ∧
      Word104.FiniteWord (pressureWord stress length cell) ∧
      intDenote out = intDenote prior + Word104.units (pressureWord stress length cell) := by
  unfold prepare_cell at actual
  obtain ⟨⟨normalStatus, afterNormal⟩, normalRead, rest⟩ := bind_success
    (normalCall stress (wordOfFin (ownerLayout stress).cells cell) budget) _ _ actual
  cases normalStatus with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStress3Error.from] at rest
  | Ok normal =>
    obtain ⟨⟨shearStatus, afterShear⟩, shearRead, rest⟩ := bind_success
      (shearCall stress (wordOfFin (ownerLayout stress).cells cell) afterNormal) _ _ rest
    cases shearStatus with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStress3Error.from] at rest
    | Ok shear =>
      have room : samples.val.length < Usize.max := by
        rw [prefixLength]
        have before := cell.isLt
        scalar_tac
      obtain ⟨nextSamples, appendCall, appended⟩ :=
        spec_imp_exists (alloc.vec.Vec.push_spec samples (columnWords normal shear) room)
      change (do
        let column ← readColumn normal shear
        let words ← core.array.Array.map (BuiltinFnMut F64 U64) column core.f64.F64.to_bits
        let next ← alloc.vec.Vec.push samples words
        let pair ← Stokes3Budget.charge afterShear 1#usize
        _) = ok (core.result.Result.Ok out, grown, after) at rest
      simp only [readColumn_ok, bind_tc_ok, mapped_column, appendCall] at rest
      obtain ⟨⟨charged, afterCharge⟩, chargedCall, rest⟩ :=
        bind_success (Stokes3Budget.charge afterShear 1#usize) _ _ rest
      cases charged with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error.from] at rest
      | Ok admission =>
        cases admission
        dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at rest
        simp only [bind_tc_ok, StaggeredStress3.impl.frame, cartesian.stokes3.StokesFrame3.impl.pressure,
          cartesian.stokes3.KinematicPressure3.as_slice, pressure_read stress length cell,
          core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits] at rest
        obtain ⟨decoded, wordCall, rest⟩ := bind_success
          (Integer.word (pressureWord stress length cell)) _ _ rest
        cases decoded with
        | Err error => cases rest
        | Ok pressureInt =>
          obtain ⟨result, added, rest⟩ := bind_success (Integer.add prior pressureInt) _ _ rest
          have same := Result.ok.inj rest
          have sameStatus : result = .Ok out := congrArg Prod.fst same
          have sameSamples : nextSamples = grown := congrArg (fun item => item.2.1) same
          have sameBudget : afterCharge = after := congrArg (fun item => item.2.2) same
          subst grown after
          rw [sameStatus] at added
          have stepped : PressureSum.push prior (pressureWord stress length cell) = ok (.Ok out) := by
            simp only [PressureSum.push, SuccessfulCall.rustThen_eq, wordCall, bind_tc_ok, added]
          exact ⟨normal, shear, afterNormal, afterShear, normalRead, shearRead, appended,
            chargedCall, stepped, PressureSum.push_successful prior out _ stepped⟩

/-- A refused native normal read leaves the prefix unchanged and returns its budget. -/
theorem prepare_cell_normal_refused (normalCall shearCall : StressRead)
    (stress : StaggeredStress3) (axis cell : Usize) (samples : Columns) (prior : Integer)
    (budget after : Stokes3Budget) (reason : cartesian.stokes3.stress.Stress3Error)
    (refused : normalCall stress cell budget = ok (.Err reason, after)) :
    prepare_cell normalCall shearCall stress axis cell samples prior budget =
      ok (.Err (.Stress reason), samples, after) := by
  unfold prepare_cell
  rw [refused]
  rfl

/-- A refused native shear read leaves the prefix unchanged and returns its budget. -/
theorem prepare_cell_shear_refused (normalCall shearCall : StressRead)
    (stress : StaggeredStress3) (axis cell : Usize) (samples : Columns) (prior : Integer)
    (budget afterNormal after : Stokes3Budget) (normal : Std.Array F64 3#usize)
    (reason : cartesian.stokes3.stress.Stress3Error)
    (passed : normalCall stress cell budget = ok (.Ok normal, afterNormal))
    (refused : shearCall stress cell afterNormal = ok (.Err reason, after)) :
    prepare_cell normalCall shearCall stress axis cell samples prior budget =
      ok (.Err (.Stress reason), samples, after) := by
  unfold prepare_cell
  rw [passed]
  change (do
    let (result, next) ← shearCall stress cell afterNormal
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    _) = ok (core.result.Result.Err
      (cartesian.stokes3.stress.patch.PatchTraction3Error.Stress reason), samples, after)
  rw [refused]
  rfl

/-- A refused pressure-row charge stops before reading or adding the pressure word. -/
theorem prepare_cell_pressure_charge_refused (normalCall shearCall : StressRead)
    (stress : StaggeredStress3) (cell : Usize) (samples : Columns) (prior : Integer)
    (budget afterNormal afterShear after : Stokes3Budget) (normal shear : Std.Array F64 3#usize)
    (room : samples.val.length < Usize.max) (reason : cartesian.stokes3.Stokes3Error)
    (normalRead : normalCall stress cell budget = ok (.Ok normal, afterNormal))
    (shearRead : shearCall stress cell afterNormal = ok (.Ok shear, afterShear))
    (refused : Stokes3Budget.charge afterShear 1#usize = ok (.Err reason, after)) :
    ∃ grown : Columns, grown.val = samples.val ++ [columnWords normal shear] ∧
      prepare_cell normalCall shearCall stress 0#usize cell samples prior budget =
        ok (.Err (.Stokes reason), grown, after) := by
  obtain ⟨grown, appended, content⟩ :=
    spec_imp_exists (alloc.vec.Vec.push_spec samples (columnWords normal shear) room)
  refine ⟨grown, content, ?_⟩
  unfold prepare_cell
  rw [normalRead]
  change (do
    let (result, next) ← shearCall stress cell afterNormal
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    _) = ok (core.result.Result.Err
      (cartesian.stokes3.stress.patch.PatchTraction3Error.Stokes reason), grown, after)
  rw [shearRead]
  change (do
    let column ← readColumn normal shear
    let words ← core.array.Array.map (BuiltinFnMut F64 U64) column core.f64.F64.to_bits
    let next ← alloc.vec.Vec.push samples words
    let pair ← Stokes3Budget.charge afterShear 1#usize
    _) = ok (core.result.Result.Err
      (cartesian.stokes3.stress.patch.PatchTraction3Error.Stokes reason), grown, after)
  simp only [readColumn_ok, bind_tc_ok, mapped_column, appended, refused]
  rfl

end
end Navier.XPatchCallerCapture

/-- info: 'Navier.XPatchCallerCapture.prepare_cell_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerCapture.prepare_cell_successful

/-- info: 'Navier.XPatchCallerCapture.prepare_cell_normal_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerCapture.prepare_cell_normal_refused

/-- info: 'Navier.XPatchCallerCapture.prepare_cell_shear_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerCapture.prepare_cell_shear_refused

/-- info: 'Navier.XPatchCallerCapture.prepare_cell_pressure_charge_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerCapture.prepare_cell_pressure_charge_refused
