import Navier.Grid3ConstructorCapture.Publication
import Navier.XPatchPressureMarginCapture.Observation

/-! A successful scalar margin check on the published observation supplies
the pressure part of its constructor-bound error enclosure. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result
open Navier.Grid3 Navier.Grid3.FaceTable
open NavierGrid3ConstructorCapture.cartesian.grid (GridLimits)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout)
open Navier.XPatchCallerAssemblyCapture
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
open NavierXPatchPressureMarginCapture.cartesian.stokes3.certificate.patch_pressure (FrameCheck within_margin)
open Navier.XPatchNormalSampleBoundCapture
open Navier.XPatchPressureMarginCapture (decodeSlice margin_of_checked_observation)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.XPatchReductionSource (xComponent)
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

noncomputable section

/-- The actual constructor-bound publication and accepted margin check share
one prepared candidate and its returned X observation. The reference,
scaled dual and pressure radius are decoded from the supplied words. -/
theorem published_error_with_checked_margin [NavierSource.ProgramOperations]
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
    (budget after : Stokes3Budget) (out : PatchTraction3)
    (actual : patch_traction plan pointSupplier integralSupplier normal shear stress patch limits budget =
      ok (.Ok out, after))
    (sampleRadius : ℝ) (samples : Geometry.SignedSampleBound p inputs out sampleRadius)
    (sameFrame : FrameCheck) (reference dual : Slice U64) (pressureBits : U64)
    (marginBefore marginAfter : Stokes3Budget)
    (checked : within_margin sameFrame p out reference dual pressureBits marginBefore = ok (.Ok true, marginAfter)) :
    ∃ (refLength : reference.val.length = (sourceLayout p).cells.val)
        (dualLength : dual.val.length = (sourceLayout p).cells.val),
      let component := xComponent out.components
      Word104.FiniteWord component.center ∧ Word104.FiniteWord component.radius ∧
      0 ≤ Word104.decoded component.radius ∧
      |Word104.decoded component.center -
        XPatchRadauScaledDual.correctedReference p inputs (Geometry.geometry out)
          (XPatchNormalSample.viscousX p inputs) (decodeSlice reference refLength) (decodeSlice dual dualLength)| ≤
        Word104.decoded component.radius + (rationalWord pressureBits : ℝ) + sampleRadius := by
  obtain ⟨geometry, axis⟩ := x_geometry_admitted orientation plane startY startZ spanY spanZ patch
    planeBuilt startYBuilt startZBuilt spanYBuilt spanZBuilt patchBuilt
  obtain ⟨published⟩ := publishes_x plan pointSupplier integralSupplier normal shear native_weight_budget_laws
    stress patch limits axis budget after out actual
  have frame : out.frame = p.candidate := published.frame.trans owner
  have layout := layout_replays nativeGeometry nativeGeometry_words shape lengths gridLimits _ gridBuilt
  have outward := native_tables_outward p inputs plan normal shear stress owner patch limits axis budget after out
    actual layout geometry
  obtain ⟨refLength, dualLength, positive, nonnegative, margin⟩ :=
    margin_of_checked_observation sameFrame p inputs out frame outward reference dual pressureBits
      marginBefore marginAfter checked
  exact ⟨refLength, dualLength, published_error_of_constructors p inputs shape lengths gridLimits gridBuilt
    orientation plane startY startZ spanY spanZ patch planeBuilt startYBuilt startZBuilt spanYBuilt spanZBuilt patchBuilt
    plan normal shear stress owner limits budget after out actual sampleRadius samples
    (decodeSlice reference refLength) (decodeSlice dual dualLength) positive nonnegative margin⟩

end
end Navier.Grid3ConstructorCapture

/-- info: 'Navier.Grid3ConstructorCapture.published_error_with_checked_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.published_error_with_checked_margin
