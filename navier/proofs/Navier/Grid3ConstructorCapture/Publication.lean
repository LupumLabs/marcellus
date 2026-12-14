import Navier.Grid3ConstructorCapture.NativeGeometry
import Navier.XPatchGeometryCapture.Assembly
import Navier.Grid3.XPatchRadauPublication

/-! The successful grid and patch constructors give the original layout,
length and patch words consumed by a successful prepared X observation. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result
open Navier.Grid3 Navier.Grid3.FaceTable
open NavierGrid3ConstructorCapture.cartesian.grid (GridLimits)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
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
open Navier.XPatchNormalSampleBoundCapture
open Navier.XPatchReductionSource (xComponent)
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false

noncomputable section

/-- A successful emitted grid construction returning the exact prepared
operator's grid supplies the layout replay used for outward tables. The
exact words for the X patch also come from the emitted constructors. -/
theorem published_error_of_constructors [NavierSource.ProgramOperations]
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
    (pRef w : Cells (sourceLayout p) → ℝ) (positive : ∀ axis, 0 < inverseValue p axis)
    {pressureRadius : ℝ} (nonnegative : 0 ≤ pressureRadius)
    (margin : XPatchRadauScaledDual.PressureMargin p inputs (Geometry.geometry out) pRef w pressureRadius) :
    let output := xComponent out.components
    Word104.FiniteWord output.center ∧ Word104.FiniteWord output.radius ∧
      0 ≤ Word104.decoded output.radius ∧
      |Word104.decoded output.center -
        XPatchRadauScaledDual.correctedReference p inputs (Geometry.geometry out)
          (XPatchNormalSample.viscousX p inputs) pRef w| ≤
        Word104.decoded output.radius + pressureRadius + sampleRadius := by
  obtain ⟨geometry, axis⟩ := x_geometry_admitted orientation plane startY startZ spanY spanZ patch
    planeBuilt startYBuilt startZBuilt spanYBuilt spanZBuilt patchBuilt
  have layout := layout_replays nativeGeometry nativeGeometry_words shape lengths gridLimits _ gridBuilt
  exact XPatchRadauPublication.published_error p inputs plan pointSupplier integralSupplier normal shear
    native_weight_budget_laws stress owner patch limits axis budget after out actual
    (native_tables_outward p inputs plan normal shear stress owner patch limits axis budget after out
      actual layout geometry)
    sampleRadius samples pRef w positive nonnegative margin

end
end Navier.Grid3ConstructorCapture

/--
info: 'Navier.Grid3ConstructorCapture.published_error_of_constructors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.published_error_of_constructors
