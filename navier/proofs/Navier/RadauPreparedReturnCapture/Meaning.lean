import Navier.RadauPreparedReturnCapture.Funs
import Navier.RadauClockSeamCapture.Meaning

/-! The checked owned construction feeds the exact final prepared literal.
The solver branch and the original clock call are explicit at that caller. -/

namespace Navier.RadauPreparedReturnCapture

open Aeneas Aeneas.Std Result
open NavierRadauPreparedReturnCapture (F64)
open NavierRadauPreparedReturnCapture.cartesian.stokes3
  (FaceVelocity3 KinematicPressure3 Stokes3Budget StokesFrame3)
open NavierRadauPreparedReturnCapture.cartesian.stokes3.radau
  (RadauTransport3Diagnostics RadauTransport3Receipt RadauTransport3ReceiptParts
   prepare_converged_fields stamp_radau_frames)
open NavierRadauEndpointLimitCapture.cartesian.stokes3 (StokesState3)
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierRadauClockSeamCapture (ClockOperations)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau.clock (Discrepancy times)
open Navier.RadauClockSeamCapture (prepared_time_words)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

/-- The two owned returns retain the emitted stamp, checked subtraction and
all original receipt fields. -/
structure FieldsReturned (velocity : FaceVelocity3 × FaceVelocity3)
    (pressure : KinematicPressure3 × KinematicPressure3) (parts : RadauTransport3ReceiptParts)
    (start : U64) (budget : Stokes3Budget) (candidate : StokesFrame3)
    (receipt : RadauTransport3Receipt) : Prop where
  stamp : stamp_radau_frames velocity.1 pressure.1 velocity.2 pressure.2 parts.times parts.step =
    ok (receipt.one_third, candidate)
  operations : start - budget.remaining = ok receipt.operations
  receiptFields : receipt = {
    forcing := parts.forcing
    times := parts.times
    timestep := parts.timestep
    step := parts.step
    limits := parts.limits
    cost := parts.cost
    initial_residual := parts.initial_residual
    source_cfl := parts.source_cfl
    iterations := parts.iterations
    operations := receipt.operations
    workspace_values := parts.workspace_values
    one_third := receipt.one_third
    diagnostics := parts.diagnostics }

/-- Invert the actual emitted owned constructor. The budget read follows its
stage stamp. -/
theorem converged_fields_successful (velocity : FaceVelocity3 × FaceVelocity3)
    (pressure : KinematicPressure3 × KinematicPressure3) (parts : RadauTransport3ReceiptParts)
    (start : U64) (budget : Stokes3Budget) (candidate : StokesFrame3)
    (receipt : RadauTransport3Receipt)
    (actual : prepare_converged_fields velocity pressure parts start budget = ok (candidate, receipt)) :
    FieldsReturned velocity pressure parts start budget candidate receipt := by
  unfold prepare_converged_fields at actual
  obtain ⟨⟨first, endpoint⟩, stamped, rest⟩ := bind_success
    (stamp_radau_frames velocity.1 pressure.1 velocity.2 pressure.2 parts.times parts.step) _ _ actual
  simp only [NavierRadauPreparedReturnCapture.cartesian.stokes3.Stokes3Budget.impl.remaining,
    bind_tc_ok] at rest
  obtain ⟨spent, charged, finished⟩ := bind_success (start - budget.remaining) _ _ rest
  have same := Result.ok.inj finished
  cases same
  exact ⟨stamped, charged, rfl⟩

/-- The prior clock theorem's stamp witness follows from the actual retained
frames and receipt of the owned constructor. -/
theorem retained_stamp (velocity : FaceVelocity3 × FaceVelocity3)
    (pressure : KinematicPressure3 × KinematicPressure3) (parts : RadauTransport3ReceiptParts)
    (start : U64) (budget : Stokes3Budget) (candidate : StokesFrame3)
    (receipt : RadauTransport3Receipt)
    (actual : prepare_converged_fields velocity pressure parts start budget = ok (candidate, receipt)) :
    stamp_radau_frames receipt.one_third.velocity receipt.one_third.pressure
      candidate.velocity candidate.pressure receipt.times receipt.step = ok (receipt.one_third, candidate) := by
  have built := converged_fields_successful velocity pressure parts start budget candidate receipt actual
  have stored := Result.ok.inj built.stamp
  have firstVelocity : receipt.one_third.velocity = velocity.1 :=
    (congrArg (fun frames => frames.1.velocity) stored).symm
  have firstPressure : receipt.one_third.pressure = pressure.1 :=
    (congrArg (fun frames => frames.1.pressure) stored).symm
  have finalVelocity : candidate.velocity = velocity.2 :=
    (congrArg (fun frames => frames.2.velocity) stored).symm
  have finalPressure : candidate.pressure = pressure.2 :=
    (congrArg (fun frames => frames.2.pressure) stored).symm
  have clock : receipt.times = parts.times := congrArg (fun receipt : RadauTransport3Receipt => receipt.times) built.receiptFields
  have step : receipt.step = parts.step := congrArg (fun receipt : RadauTransport3Receipt => receipt.step) built.receiptFields
  rw [firstVelocity, firstPressure, finalVelocity, finalPressure, clock, step]
  exact built.stamp

/-- The original solver comparison of measured residual and endpoint limit. -/
abbrev ConvergenceCall := RadauTransport3Diagnostics → F64 → Result Bool

/-- Explicit source-caller boundary at the native accepted branch. The
converged call and final borrowed literal refer to the actual owned results. -/
structure AcceptedReturn (converges : ConvergenceCall) (source : StokesState3)
    (velocity : FaceVelocity3 × FaceVelocity3) (pressure : KinematicPressure3 × KinematicPressure3)
    (parts : RadauTransport3ReceiptParts) (start : U64) (budget : Stokes3Budget)
    (p : PreparedRadauTransport3) : Prop where
  convergence : converges parts.diagnostics parts.limits.endpoint.momentum = ok true
  fields : prepare_converged_fields velocity pressure parts start budget = ok (p.candidate, p.receipt)
  sourceBorrow : p.source = source

/-- Original clock words transferred to the same canonical prepared result
supplied by the accepted branch. -/
theorem prepared_time_from_return (primitive : ClockOperations) (converges : ConvergenceCall)
    (source : StokesState3) (velocity : FaceVelocity3 × FaceVelocity3)
    (pressure : KinematicPressure3 × KinematicPressure3)
    (parts : RadauTransport3ReceiptParts) (start : U64) (budget : Stokes3Budget)
    (p : PreparedRadauTransport3)
    (accepted : AcceptedReturn converges source velocity pressure parts start budget p)
    (discrepancies : Array Discrepancy 2#usize)
    (clocked : times primitive source.current.time parts.timestep = ok (.Ok (parts.times, discrepancies))) :
    p.candidate.time.bits = p.receipt.times.endpoint.bits ∧
    p.receipt.one_third.time.bits = p.receipt.times.one_third.bits ∧
    p.candidate.step = p.receipt.step ∧
    primitive.addDelta source.current.time parts.timestep = ok p.candidate.time := by
  have built := converged_fields_successful velocity pressure parts start budget p.candidate p.receipt
    accepted.fields
  have sameDuration : p.receipt.timestep = parts.timestep :=
    congrArg (fun receipt : RadauTransport3Receipt => receipt.timestep) built.receiptFields
  have sameClock : p.receipt.times = parts.times :=
    congrArg (fun receipt : RadauTransport3Receipt => receipt.times) built.receiptFields
  have stamped := retained_stamp velocity pressure parts start budget p.candidate p.receipt accepted.fields
  have preparedClock : times primitive p.source.current.time p.receipt.timestep =
      ok (.Ok (p.receipt.times, discrepancies)) := by
    rw [accepted.sourceBorrow, sameDuration, sameClock]
    exact clocked
  obtain ⟨_, _, first, endpoint, step, added⟩ := prepared_time_words primitive p discrepancies preparedClock stamped
  rw [accepted.sourceBorrow, sameDuration] at added
  exact ⟨endpoint, first, step, added⟩

end Navier.RadauPreparedReturnCapture

/-- info: 'Navier.RadauPreparedReturnCapture.converged_fields_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauPreparedReturnCapture.converged_fields_successful

/-- info: 'Navier.RadauPreparedReturnCapture.retained_stamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauPreparedReturnCapture.retained_stamp

/-- info: 'Navier.RadauPreparedReturnCapture.prepared_time_from_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauPreparedReturnCapture.prepared_time_from_return
