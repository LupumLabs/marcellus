import Navier.Semantics.DriftRisingRampPort
import Navier.DriftRisingAffineBoundCapture.PortFamily

/-! The two retained-word ramps use the same normalized physical profile. -/

namespace Navier.DriftRisingMomentPilot

open MeasureTheory
open Navier.Semantics.FreeSurfaceModeFamily (Point)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.DriftPort (SpeedOf)
open Navier.Semantics.DriftRisingRamp (normalizedShearL2 ae_normalized_speedOf)
open Navier.DriftBaseWindowPilot (durationValue stressValue)
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.rising

set_option autoImplicit false

/-- The affine assessment's retained stress and duration give its exact port speed and shear. -/
theorem ae_speedOf_normalizedAffineRamp (p : Point) (out : affine_bound.AffineBoundAssessment)
    {first last : ℝ} (start : 0 ≤ first) :
    let a := (stressValue out.ramp.stress_window 1 : ℝ) /
      ((durationValue out.ramp.stress_window : ℝ) * p.1.density)
    ∀ᵐ t ∂timeMeasure first last,
      SpeedOf p (normalizedShearL2 p a t) (normalizedAffineRampSpeed p out t) :=
  ae_normalized_speedOf p _ start

/-- The half assessment's retained stress and duration give its exact port speed and shear. -/
theorem ae_speedOf_normalizedRamp (p : Point) (out : RisingMomentAssessment)
    {first last : ℝ} (start : 0 ≤ first) :
    let a := (stressValue out.ramp.stress_window 1 : ℝ) /
      ((durationValue out.ramp.stress_window : ℝ) * p.1.density)
    ∀ᵐ t ∂timeMeasure first last,
      SpeedOf p (normalizedShearL2 p a t) (normalizedRampSpeed p out t) :=
  ae_normalized_speedOf p _ start

end Navier.DriftRisingMomentPilot

/-- info: 'Navier.DriftRisingMomentPilot.ae_speedOf_normalizedAffineRamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.ae_speedOf_normalizedAffineRamp

/-- info: 'Navier.DriftRisingMomentPilot.ae_speedOf_normalizedRamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.ae_speedOf_normalizedRamp
