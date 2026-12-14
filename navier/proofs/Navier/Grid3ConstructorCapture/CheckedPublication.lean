import Navier.Grid3ConstructorCapture.PressureMargin
import Navier.XPatchNormalSampleBoundCapture.CheckerBound

/-! Both checks consume the same published X observation and thread its
returned budget through the sample and pressure comparisons in order. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result
open Navier.Grid3
open NavierGrid3ConstructorCapture.cartesian.grid (GridLimits)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture (PressureInputs sourceLayout)
open Navier.XPatchCallerAssemblyCapture (pointSupplier integralSupplier native_tables_outward)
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

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

noncomputable section

/-- Successful publication and its two ordered accepted checks give the bound
on the published X component at the original two radius words. -/
theorem published_error_with_checks [NavierSource.ProgramOperations]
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
    (finite : ∀ (fits : ObservationFits p out) cell, XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p out fits cell)))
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
  obtain ⟨geometry, axis⟩ := x_geometry_admitted orientation plane startY startZ spanY spanZ patch
    planeBuilt startYBuilt startZBuilt spanYBuilt spanZBuilt patchBuilt
  have layout := layout_replays nativeGeometry nativeGeometry_words shape lengths gridLimits _ gridBuilt
  have outward := native_tables_outward p inputs plan normal shear stress owner patch limits axis budget patchAfter out
    published layout geometry
  have samples : Geometry.SignedSampleBound p inputs out (rationalWord sampleLimit.bits) := by
    simpa only [XPatchPressureGauge.decoded_same] using
      signed_sample_bound_of_check p inputs out outward finite sampleLimit patchAfter sampleAfter sampleChecked
  exact published_error_with_checked_margin p inputs shape lengths gridLimits gridBuilt orientation
    plane startY startZ spanY spanZ patch planeBuilt startYBuilt startZBuilt spanYBuilt spanZBuilt patchBuilt
    plan normal shear stress owner limits budget patchAfter out published (rationalWord sampleLimit.bits) samples
    sameFrame reference dual pressureBits sampleAfter pressureAfter pressureChecked

end
end Navier.Grid3ConstructorCapture

/-- info: 'Navier.Grid3ConstructorCapture.published_error_with_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.published_error_with_checks
