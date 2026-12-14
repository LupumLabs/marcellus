import Navier.FreeSurfaceResponseCurl.Continuation.Quadratic
import Navier.FreeSurfaceResponseCurl.Projection.StepProjection

/-! Velocity reconstruction in the same active span on both sides of a kick. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Projection Transport

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def phaseRate (a b : Rate) : RealRate := fun s m ph i =>
  (a s m ph i : ℝ) + inverseRootTwo * (b s m ph i : ℝ)

def phaseVelocity (p : Parameters) (order : Order) (a b : Rate) : SlabVelocity :=
  activeVelocity p order (phaseRate a b)

theorem phaseVelocity_eq (p : Parameters) (order : Order) (a b : Rate) :
    phaseVelocity p order a b = fun z x i =>
      rationalVelocity p order a z x i + inverseRootTwo * rationalVelocity p order b z x i := by
  unfold phaseVelocity phaseRate rationalVelocity
  exact activeVelocity_add_scaled p order _ _ _

theorem rationalVelocity_add_scaled (p : Parameters) (order : Order) (a b : Rate) (c : ℚ) :
    rationalVelocity p order (a + durationRate c b) = fun z x i =>
      rationalVelocity p order a z x i + (c : ℝ) * rationalVelocity p order b z x i := by
  simp only [rationalVelocity, Pi.add_apply, durationRate, Rat.cast_add, Rat.cast_mul,
    activeVelocity_add_scaled]

theorem rationalVelocity_add (p : Parameters) (order : Order) (a b : Rate) :
    rationalVelocity p order (a + b) = fun z x i =>
      rationalVelocity p order a z x i + rationalVelocity p order b z x i := by
  simp only [rationalVelocity, Pi.add_apply, Rat.cast_add]
  simpa only [one_mul] using activeVelocity_add_scaled p order
    (fun s m ph i => (a s m ph i : ℝ)) (fun s m ph i => (b s m ph i : ℝ)) 1

theorem phaseVelocity_add_scaled (p : Parameters) (order : Order) (a b c d : Rate) (dt : ℚ) :
    phaseVelocity p order (a + durationRate dt c) (b + durationRate dt d) = fun z x i =>
      phaseVelocity p order a b z x i + (dt : ℝ) * phaseVelocity p order c d z x i := by
  simp only [phaseVelocity_eq, rationalVelocity_add_scaled]
  funext z x i
  ring

theorem sourceSplitVelocity_eq_phase {receipt : Navier.FreeSurfaceResponseDetail.Receipt}
    (endpoint : Transport.Source.Endpoint receipt)
    (admitted : Navier.FreeSurfaceResponseVerticalEnstrophy.AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) (g : Rate) :
    sourceSplitVelocity endpoint admitted g =
      phaseVelocity (Navier.FreeSurfaceResponseVerticalEnstrophy.originalParameters receipt admitted)
        (sourceOrder endpoint) (sourceRate endpoint) (durationRate (sourceDuration endpoint) g) := by
  rw [sourceSplitVelocity, sourceEndpointVelocity_eq_rational endpoint admitted durationPositive,
    phaseVelocity_eq, rationalVelocity_durationRate, sourceDuration_cast]
  funext z x i
  unfold splitVelocity inverseRootTwo
  ring

end
end Navier.FreeSurfaceResponseCurl.Continuation
