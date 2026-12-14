import Navier.XPatchNormalSampleBoundCapture.Completion
import Navier.Grid3.XPatchRadauScaledDual

open Aeneas Aeneas.Std Result
open NavierXPatchNormalSampleBoundCapture
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)

namespace Navier.XPatchNormalSampleBoundCapture.PressureFold

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.stress.patch.normal_sample_bound (within_absolute_limit)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)

set_option autoImplicit false
set_option warningAsError true

/-- Use the accepted original sample radius and the separate scaled-dual
pressure margin for the same borrowed X patch and prepared Radau step. -/
theorem fold_error (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (obs : PatchTraction3) (fits : ObservationFits p obs)
    (outward : Geometry.OutwardTables p obs)
    (finite : ∀ cell, XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))
    (limit : F64) (budget after : Stokes3Budget)
    (actual : within_absolute_limit obs limit budget = ok (.Ok true, after))
    (pRef w : Cells (sourceLayout p) → ℝ) (positive : ∀ axis, 0 < inverseValue p axis)
    {pressureRadius : ℝ} (nonnegative : 0 ≤ pressureRadius)
    (margin : XPatchRadauScaledDual.PressureMargin p inputs (Geometry.geometry obs) pRef w pressureRadius) :
    |XPatchPressure.fold inputs.admitted ((Geometry.geometry obs).words p)
      (XPatchPressure.decode (sampleWords p obs fits)) (pressureValues p inputs 1) -
      XPatchRadauScaledDual.correctedReference p inputs (Geometry.geometry obs)
        (XPatchNormalSample.viscousX p inputs) pRef w| ≤
      pressureRadius + (rationalWord limit.bits : ℝ) :=
  XPatchRadauScaledDual.fold_error p inputs rows (Geometry.geometry obs) (sampleWords p obs fits)
    (XPatchNormalSample.viscousX p inputs) pRef w positive nonnegative margin
    (Completion.within_absolute_limit_sound p inputs obs fits outward finite limit budget after actual)

end Navier.XPatchNormalSampleBoundCapture.PressureFold

/-- info: 'Navier.XPatchNormalSampleBoundCapture.PressureFold.fold_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.PressureFold.fold_error
