import Navier.Stokes3FrameInitCapture.FrameTrace
import Navier.Stokes3FrameInitCapture.Frequency
import Navier.Stokes3ViscosityProducerCapture.Producer

/-! The successful native frame uses its actual physical period and viscosity words. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate

namespace Navier.Stokes3FrameInitCapture.Frame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

open FrameTrace (Problem Surface Curve Support Axis Plan Output)

theorem successful (p : Problem) (surfaceInput : Surface) (curve : Curve)
    (supportInput : Support) (component : Axis) (plan : Plan) (pi : Array I128 2#usize)
    (out : Output) (positive : Frequency.PositiveStored p.lengths)
    (denominatorPositive : 0 < p.viscosity.d.val) (viscosityNonnegative : 0 ≤ p.viscosity.n.val)
    (called : observation.row.frame p surfaceInput curve supportInput component plan pi = ok (.Ok out)) :
    Frequency.CommonScale p.lengths out.scale out.period ∧
      (out.viscous.val[0]!.val : ℝ) ≤
        (2 ^ 48 : ℝ) * ((p.viscosity.n.val : ℝ) / p.viscosity.d.val) * (2 * Real.pi / out.period.val) ∧
      (2 ^ 48 : ℝ) * ((p.viscosity.n.val : ℝ) / p.viscosity.d.val) * (2 * Real.pi / out.period.val) ≤
        (out.viscous.val[1]!.val : ℝ) := by
  obtain ⟨frequencyCall, viscosityCall⟩ :=
    FrameTrace.successful p surfaceInput curve supportInput component plan pi out called
  have common := Frequency.frequency_scale_successful p.lengths out.scale out.period positive frequencyCall
  exact ⟨common, Navier.Stokes3ViscosityProducerCapture.viscosity_fixed_encloses
    p.viscosity out.period out.viscous denominatorPositive viscosityNonnegative common.1 viscosityCall⟩

end Navier.Stokes3FrameInitCapture.Frame

/-- info: 'Navier.Stokes3FrameInitCapture.Frame.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frame.successful
