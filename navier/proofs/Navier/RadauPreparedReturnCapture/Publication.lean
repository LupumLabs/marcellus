import Navier.RadauPreparedReturnCapture.Meaning
import Navier.Grid3ConstructorCapture.FinitePublication

/-! Link the actual owned return to the source-derived published X frame.
The publication and sample call share the same observation and budgets. -/

namespace Navier.RadauPreparedReturnCapture

open Aeneas Aeneas.Std Result
open Navier.Grid3 FaceTable
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout)
open Navier.Grid3ConstructorCapture (checked_publication_words)
open NavierRadauPreparedReturnCapture (F64)
open NavierRadauPreparedReturnCapture.cartesian.stokes3 (FaceVelocity3 KinematicPressure3 Stokes3Budget)
open NavierRadauPreparedReturnCapture.cartesian.stokes3.radau (RadauTransport3Receipt RadauTransport3ReceiptParts)
open NavierRadauEndpointLimitCapture.cartesian.stokes3 (StokesState3)
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierRadauClockSeamCapture (ClockOperations)
open NavierRadauClockSeamCapture.cartesian.stokes3.radau.clock (Discrepancy times)
open NavierGrid3Source.cartesian.grid3 (Axis3)
open Navier.XPatchCallerAssemblyCapture (pointSupplier integralSupplier)
open NavierXPatchCallerAssemblyCapture (PlanCall)
open NavierXPatchCallerAssemblyCapture.cartesian.stokes3.stress.patch (PatchTraction3Limits)
open NavierXPatchCallerAssemblyCapture.cartesian.stokes3.stress.patch.StaggeredStress3 (patch_traction)
open NavierXPatchCallerCapture (StressRead)
open NavierXPatchCallerCapture.cartesian.stokes3.stress (StaggeredStress3)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch (PeriodicPatch3)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch.normal_sample_bound (within_absolute_limit)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

/-- The actual publication and completed checker read the same prepared
return. Its published time comes from the endpoint addition at the original
duration, and its sample words pass the existing source-derived domains. -/
theorem checked_publication_from_return [NavierSource.ProgramOperations]
    (primitive : ClockOperations) (converges : ConvergenceCall) (source : StokesState3)
    (velocity : FaceVelocity3 × FaceVelocity3) (pressure : KinematicPressure3 × KinematicPressure3)
    (parts : RadauTransport3ReceiptParts) (start : U64) (solverBudget : Stokes3Budget)
    (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (accepted : AcceptedReturn converges source velocity pressure parts start solverBudget p)
    (discrepancies : Array Discrepancy 2#usize)
    (clocked : times primitive source.current.time parts.timestep = ok (.Ok (parts.times, discrepancies)))
    (plan : PlanCall) (normal shear : StressRead) (stress : StaggeredStress3)
    (owner : stress.frame = p.candidate) (patch : PeriodicPatch3) (axis : patch.axis = Axis3.X)
    (limits : PatchTraction3Limits) (budget patchAfter : Stokes3Budget) (out : PatchTraction3)
    (published : patch_traction plan pointSupplier integralSupplier normal shear stress patch limits budget =
      ok (.Ok out, patchAfter))
    (sampleLimit : F64) (sampleAfter : Stokes3Budget) (passed : Bool)
    (sampleChecked : within_absolute_limit out sampleLimit patchAfter = ok (.Ok passed, sampleAfter)) :
    p.source = source ∧
    ∃ fits : ObservationFits p out,
      out.frame.time.bits = parts.times.endpoint.bits ∧ out.frame.step = parts.step ∧
      primitive.addDelta source.current.time parts.timestep = ok out.frame.time ∧
      ∀ cell, XPatchNormalSample.FiniteWords
        (XPatchNormalSample.preparedWords p inputs cell (sampleWords p out fits cell)) := by
  have fields := converged_fields_successful velocity pressure parts start solverBudget
    p.candidate p.receipt accepted.fields
  have retainedTimes : p.receipt.times = parts.times :=
    congrArg (fun receipt : RadauTransport3Receipt => receipt.times) fields.receiptFields
  have retainedStep : p.receipt.step = parts.step :=
    congrArg (fun receipt : RadauTransport3Receipt => receipt.step) fields.receiptFields
  obtain ⟨endpointTime, _, endpointStep, added⟩ :=
    prepared_time_from_return primitive converges source velocity pressure parts start solverBudget p
      accepted discrepancies clocked
  obtain ⟨fits, observedTime, observedStep, finiteWords⟩ :=
    checked_publication_words p inputs plan normal shear stress owner patch axis limits budget
      patchAfter out published sampleLimit sampleAfter passed sampleChecked
  rw [retainedTimes] at endpointTime
  refine ⟨accepted.sourceBorrow, fits, observedTime.trans endpointTime,
    observedStep.trans (endpointStep.trans retainedStep), ?_, finiteWords⟩
  exact (congrArg (fun frame => frame.time) fits.frame).symm ▸ added

end Navier.RadauPreparedReturnCapture

/-- info: 'Navier.RadauPreparedReturnCapture.checked_publication_from_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauPreparedReturnCapture.checked_publication_from_return
