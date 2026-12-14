import Navier.RhsCallerSource.Funs

/-! Native RHS returns pass both actual shape checks around assembly. -/

open Aeneas Aeneas.Std Result
open NavierRhsCallerSource

namespace Navier.SourceProofs.RhsNative

variable [NavierSource.PublicTypes]

theorem shape_refused (model : periodic.PeriodicTransport) (values : Slice F64)
    (different : values.val.length ≠ model.cells.val) :
    periodic.PeriodicTransport.check_field model values =
      ok (.Err (.Shape model.cells (Slice.len values))) := by
  have unequal : Slice.len values ≠ model.cells := by scalar_tac
  simp only [periodic.PeriodicTransport.check_field, bne_iff_ne]
  exact if_pos unequal

theorem checked_shape (model : periodic.PeriodicTransport) (values : Slice F64)
    (actual : periodic.PeriodicTransport.check_field model values = ok (.Ok ())) :
    values.val.length = model.cells.val := by
  by_contra different
  rw [shape_refused model values different] at actual
  cases actual

variable [Operations]

structure Execution (model : periodic.PeriodicTransport) (source : Slice F64)
    (returned : alloc.vec.Vec F64) : Prop where
  input_checked : periodic.PeriodicTransport.check_field model source = ok (.Ok ())
  assembled : periodic.assemble_rhs source model.right_rate model.left_rate = ok returned
  output_checked : periodic.PeriodicTransport.check_field model (alloc.vec.Vec.deref returned) = ok (.Ok ())

theorem rhs_returned (model : periodic.PeriodicTransport) (source : Slice F64)
    (returned : alloc.vec.Vec F64)
    (actual : periodic.PeriodicTransport.rhs model source = ok (.Ok returned)) :
    Execution model source returned := by
  cases input : periodic.PeriodicTransport.check_field model source with
  | fail error => simp only [periodic.PeriodicTransport.rhs, input, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [periodic.PeriodicTransport.rhs, input, bind_tc_div, reduceCtorEq] at actual
  | ok result =>
    cases result with
    | Err error =>
      simp! only [periodic.PeriodicTransport.rhs, input, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        Result.ok.injEq, reduceCtorEq] at actual
    | Ok checked =>
      cases checked
      cases assembled : periodic.assemble_rhs source model.right_rate model.left_rate with
      | fail error => simp! only [periodic.PeriodicTransport.rhs, input, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, assembled, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [periodic.PeriodicTransport.rhs, input, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, assembled, bind_tc_div, reduceCtorEq] at actual
      | ok values =>
        cases output : periodic.PeriodicTransport.check_field model (alloc.vec.Vec.deref values) with
        | fail error => simp! only [periodic.PeriodicTransport.rhs, input, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch, assembled, output, bind_tc_fail, reduceCtorEq] at actual
        | div => simp! only [periodic.PeriodicTransport.rhs, input, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch, assembled, output, bind_tc_div, reduceCtorEq] at actual
        | ok result =>
          cases result with
          | Err error =>
            simp! only [periodic.PeriodicTransport.rhs, input, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch, assembled, output,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              Result.ok.injEq, reduceCtorEq] at actual
          | Ok checked =>
            cases checked
            simp! only [periodic.PeriodicTransport.rhs, input, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch, assembled, output,
              Result.ok.injEq, core.result.Result.Ok.injEq] at actual
            subst returned
            exact ⟨input, assembled, output⟩

theorem rhs_shapes (model : periodic.PeriodicTransport) (source : Slice F64)
    (returned : alloc.vec.Vec F64)
    (actual : periodic.PeriodicTransport.rhs model source = ok (.Ok returned)) :
    source.val.length = model.cells.val ∧ returned.val.length = model.cells.val := by
  have execution := rhs_returned model source returned actual
  exact ⟨checked_shape model source execution.input_checked,
    checked_shape model (alloc.vec.Vec.deref returned) execution.output_checked⟩

theorem rhs_checked (model : periodic.PeriodicTransport) (source : Slice F64)
    (returned : alloc.vec.Vec F64) (execution : Execution model source returned) :
    periodic.PeriodicTransport.rhs model source = ok (.Ok returned) := by
  simp! only [periodic.PeriodicTransport.rhs, execution.input_checked, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, execution.assembled, execution.output_checked]

theorem rhs_input_refused (model : periodic.PeriodicTransport) (source : Slice F64)
    (error : NumericalError)
    (refused : periodic.PeriodicTransport.check_field model source = ok (.Err error)) :
    periodic.PeriodicTransport.rhs model source = ok (.Err error) := by
  simp! only [periodic.PeriodicTransport.rhs, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem rhs_output_refused (model : periodic.PeriodicTransport) (source : Slice F64)
    (returned : alloc.vec.Vec F64) (error : NumericalError)
    (checked : periodic.PeriodicTransport.check_field model source = ok (.Ok ()))
    (assembled : periodic.assemble_rhs source model.right_rate model.left_rate = ok returned)
    (refused : periodic.PeriodicTransport.check_field model (alloc.vec.Vec.deref returned) = ok (.Err error)) :
    periodic.PeriodicTransport.rhs model source = ok (.Err error) := by
  simp! only [periodic.PeriodicTransport.rhs, checked, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, assembled, refused,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem rhs_input_shape_refused (model : periodic.PeriodicTransport) (source : Slice F64)
    (different : source.val.length ≠ model.cells.val) :
    periodic.PeriodicTransport.rhs model source =
      ok (.Err (.Shape model.cells (Slice.len source))) :=
  rhs_input_refused model source _ (shape_refused model source different)

theorem rhs_output_shape_refused (model : periodic.PeriodicTransport) (source : Slice F64)
    (returned : alloc.vec.Vec F64)
    (checked : periodic.PeriodicTransport.check_field model source = ok (.Ok ()))
    (assembled : periodic.assemble_rhs source model.right_rate model.left_rate = ok returned)
    (different : returned.val.length ≠ model.cells.val) :
    periodic.PeriodicTransport.rhs model source =
      ok (.Err (.Shape model.cells (Slice.len (alloc.vec.Vec.deref returned)))) :=
  rhs_output_refused model source returned _ checked assembled
    (shape_refused model (alloc.vec.Vec.deref returned) different)

end Navier.SourceProofs.RhsNative

/-- info: 'Navier.SourceProofs.RhsNative.shape_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.shape_refused

/-- info: 'Navier.SourceProofs.RhsNative.checked_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.checked_shape

/-- info: 'Navier.SourceProofs.RhsNative.Execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.Execution

/-- info: 'Navier.SourceProofs.RhsNative.rhs_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_returned

/-- info: 'Navier.SourceProofs.RhsNative.rhs_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_shapes

/-- info: 'Navier.SourceProofs.RhsNative.rhs_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_checked

/-- info: 'Navier.SourceProofs.RhsNative.rhs_input_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_input_refused

/-- info: 'Navier.SourceProofs.RhsNative.rhs_output_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_output_refused

/-- info: 'Navier.SourceProofs.RhsNative.rhs_input_shape_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_input_shape_refused

/-- info: 'Navier.SourceProofs.RhsNative.rhs_output_shape_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_output_shape_refused
