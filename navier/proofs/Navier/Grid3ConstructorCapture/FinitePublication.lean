import Navier.Grid3ConstructorCapture.CheckedPublication
import Navier.XPatchNormalSampleBoundCapture.FiniteWords

/-! The successful native scan supplies its own finite-word domain on the
same candidate and in the same budget order as the public X observation. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result
open Navier.Grid3 FaceTable
open NavierGrid3ConstructorCapture.cartesian.grid (GridLimits)
open NavierGrid3Source.cartesian.grid3 (Axis3)
open NavierGrid3Source.cartesian.grid3.stress (velocity_pair)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout)
open Navier.XPatchCallerAssemblyCapture (pointSupplier integralSupplier publishes_x native_weight_budget_laws)
open Navier.XPatchGeometryCapture (TurnConstructed SpanConstructed x_geometry_admitted)
open NavierXPatchCallerAssemblyCapture (PlanCall)
open NavierXPatchCallerAssemblyCapture.cartesian.stokes3.stress.patch (PatchTraction3Limits)
open NavierXPatchCallerAssemblyCapture.cartesian.stokes3.stress.patch.StaggeredStress3 (patch_traction)
open NavierXPatchCallerCapture (StressRead)
open NavierXPatchCallerCapture.cartesian.stokes3.stress (StaggeredStress3)
open NavierXPatchReductionSource.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch
  (PatchOrientation3 PeriodicPatch3 RationalTurn3 TurnSpan3)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open NavierXPatchNormalSampleBoundCapture (F64)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch.normal_sample_bound (within_absolute_limit)
open NavierXPatchPressureMarginCapture.cartesian.stokes3.certificate.patch_pressure (FrameCheck within_margin)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Navier.XPatchNormalSampleBoundCapture
open Navier.XPatchPressureMarginCapture (decodeSlice)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.XPatchReductionSource (xComponent)
open Navier.PeriodicPatchTractionSource
open Navier.Grid3Source.StressIncidence (pair pair_eq)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

noncomputable section

/-- The actual X-normal pair on the retained candidate reads its negative
word from the periodic X predecessor in the original source layout. -/
theorem candidate_x_predecessor (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (cell : Cells (sourceLayout p)) :
    let grid := sourceLayout p
    let previous := FaceTable.neighbor grid inputs.admitted Axis3.X false cell
    ∃ read,
      velocity_pair p.candidate.velocity.operator.grid.layout
        (wordOfFin grid.cells cell) Axis3.X Axis3.X false = ok (some read) ∧
      read.negative = wordOfFin grid.faces (FaceTable.encode grid inputs.admitted (0, previous)) := by
  refine ⟨pair (sourceLayout p) inputs.admitted cell 0 0 false,
    XPatchNormalSample.prepared_pair p inputs cell, ?_⟩
  rw [pair_eq]
  rfl

/-- The publication retains the candidate frame, including its own time and
step. The actual completed sample scan establishes the domain of every selected
original row on that observation. -/
theorem checked_publication_words [NavierSource.ProgramOperations]
    (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (plan : PlanCall) (normal shear : StressRead) (stress : StaggeredStress3)
    (owner : stress.frame = p.candidate) (patch : PeriodicPatch3) (axis : patch.axis = Axis3.X)
    (limits : PatchTraction3Limits) (budget patchAfter : Stokes3Budget) (out : PatchTraction3)
    (published : patch_traction plan pointSupplier integralSupplier normal shear stress patch limits budget =
      ok (.Ok out, patchAfter))
    (sampleLimit : F64) (sampleAfter : Stokes3Budget) (passed : Bool)
    (sampleChecked : within_absolute_limit out sampleLimit patchAfter = ok (.Ok passed, sampleAfter)) :
    ∃ fits : ObservationFits p out,
      out.frame.time.bits = p.candidate.time.bits ∧ out.frame.step = p.candidate.step ∧
      ∀ cell, XPatchNormalSample.FiniteWords
        (XPatchNormalSample.preparedWords p inputs cell (sampleWords p out fits cell)) := by
  obtain ⟨publication⟩ := publishes_x plan pointSupplier integralSupplier normal shear native_weight_budget_laws
    stress patch limits axis budget patchAfter out published
  have frame := publication.frame.trans owner
  obtain ⟨fits, _⟩ := Entry.stages p inputs out frame sampleLimit patchAfter sampleAfter passed sampleChecked
  exact ⟨fits, congrArg (fun frame => frame.time.bits) frame, congrArg (fun frame => frame.step) frame,
    finite_words_of_check_success p inputs out fits sampleLimit patchAfter sampleAfter passed sampleChecked⟩

/-- The existing constructor-bound centre error follows from both accepted
native checks without a separate finite-sample hypothesis. -/
theorem published_error_with_checks_of_success [NavierSource.ProgramOperations]
    (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (shape : Triple) (lengths : Std.Array NavierSource.F64 3#usize)
    (gridLimits : GridLimits)
    (gridBuilt : NavierGrid3ConstructorCapture.cartesian.grid3.Grid3.new
      nativeGeometry shape lengths gridLimits = ok (.Ok p.source.current.velocity.operator.grid))
    (orientation : PatchOrientation3) (plane startY startZ : RationalTurn3) (spanY spanZ : TurnSpan3)
    (patch : PeriodicPatch3) (planeBuilt : TurnConstructed plane)
    (startYBuilt : TurnConstructed startY) (startZBuilt : TurnConstructed startZ)
    (spanYBuilt : SpanConstructed spanY) (spanZBuilt : SpanConstructed spanZ)
    (patchBuilt : NavierXPatchGeometryCapture.cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.new
      NavierGrid3Source.cartesian.grid3.Axis3.X orientation plane
      (Std.Array.make 2#usize [startY, startZ]) (Std.Array.make 2#usize [spanY, spanZ]) = ok patch)
    (plan : PlanCall) (normal shear : StressRead) (stress : StaggeredStress3)
    (owner : stress.frame = p.candidate) (limits : PatchTraction3Limits)
    (budget patchAfter : Stokes3Budget) (out : PatchTraction3)
    (published : patch_traction plan pointSupplier integralSupplier normal shear stress patch limits budget =
      ok (.Ok out, patchAfter))
    (sampleLimit : F64) (sampleAfter : Stokes3Budget)
    (sampleChecked : within_absolute_limit out sampleLimit patchAfter = ok (.Ok true, sampleAfter))
    (sameFrame : FrameCheck) (reference dual : Slice U64) (pressureBits : U64) (pressureAfter : Stokes3Budget)
    (pressureChecked : within_margin sameFrame p out reference dual pressureBits sampleAfter =
      ok (.Ok true, pressureAfter)) :
    ∃ (refLength : reference.val.length = (sourceLayout p).cells.val)
        (dualLength : dual.val.length = (sourceLayout p).cells.val),
      let component := xComponent out.components
      Word104.FiniteWord component.center ∧ Word104.FiniteWord component.radius ∧
      0 ≤ Word104.decoded component.radius ∧
      |Word104.decoded component.center -
        XPatchRadauScaledDual.correctedReference p inputs (Geometry.geometry out)
          (XPatchNormalSample.viscousX p inputs) (decodeSlice reference refLength) (decodeSlice dual dualLength)| ≤
        Word104.decoded component.radius + (rationalWord pressureBits : ℝ) + (rationalWord sampleLimit.bits : ℝ) := by
  exact published_error_with_checks p inputs shape lengths gridLimits gridBuilt orientation
    plane startY startZ spanY spanZ patch planeBuilt startYBuilt startZBuilt spanYBuilt spanZBuilt patchBuilt
    plan normal shear stress owner limits budget patchAfter out published
    (fun fits => finite_words_of_check_success p inputs out fits sampleLimit patchAfter sampleAfter true sampleChecked)
    sampleLimit sampleAfter sampleChecked sameFrame reference dual pressureBits pressureAfter pressureChecked

end
end Navier.Grid3ConstructorCapture

/-- info: 'Navier.Grid3ConstructorCapture.candidate_x_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.candidate_x_predecessor

/-- info: 'Navier.Grid3ConstructorCapture.checked_publication_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.checked_publication_words

/-- info: 'Navier.Grid3ConstructorCapture.published_error_with_checks_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.published_error_with_checks_of_success
