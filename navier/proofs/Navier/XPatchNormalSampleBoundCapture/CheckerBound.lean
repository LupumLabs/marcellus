import Navier.XPatchNormalSampleBoundCapture.Completion

/-! An optional source checker discharges the same-observation premise.
The public patch theorem only needs the premise itself. -/

namespace Navier.XPatchNormalSampleBoundCapture

open Aeneas Aeneas.Std Result
open NavierXPatchNormalSampleBoundCapture
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open NavierXPatchNormalSampleBoundCapture.cartesian.stokes3.stress.patch.normal_sample_bound
  (within_absolute_limit)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable
open Navier.PeriodicPatchTractionSource
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)

set_option autoImplicit false

theorem signed_sample_bound_of_check (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (outward : Geometry.OutwardTables p obs)
    (finite : ∀ (fits : ObservationFits p obs) cell, XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))
    (limit : F64) (budget after : Stokes3Budget)
    (actual : within_absolute_limit obs limit budget = ok (.Ok true, after)) :
    Geometry.SignedSampleBound p inputs obs (Word104.decoded limit.bits) := by
  intro fits
  rw [XPatchPressureGauge.decoded_same]
  exact Completion.within_absolute_limit_sound p inputs obs fits outward (finite fits) limit budget after actual

end Navier.XPatchNormalSampleBoundCapture

/-- info: 'Navier.XPatchNormalSampleBoundCapture.signed_sample_bound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.signed_sample_bound_of_check
