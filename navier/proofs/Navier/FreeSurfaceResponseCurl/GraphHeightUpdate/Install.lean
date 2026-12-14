import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Receipt

/-! The height-only split update to the exact source endpoint. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Continuation GraphWindImpulse
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceHorizontalRealization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def installHeight (before : Feedback.ImpulseEndpoint) (a b : Modal.PhaseLimbs) :
    Feedback.ImpulseEndpoint :=
  ⟨before.state.add (Modal.bandInitial a b), before.timeWord⟩

@[simp] theorem installHeight_time (before : Feedback.ImpulseEndpoint) (a b : Modal.PhaseLimbs) :
    (installHeight before a b).timeWord = before.timeWord := rfl

@[simp] theorem installHeight_velocity_limbs (before : Feedback.ImpulseEndpoint) (a b : Modal.PhaseLimbs) :
    (installHeight before a b).state.rational.velocity = before.state.rational.velocity ∧
    (installHeight before a b).state.inverseRootTwo.velocity = before.state.inverseRootTwo.velocity := by
  constructor <;> funext s m ph i <;> cases s <;>
    simp [installHeight, Wake.SplitState.add, Wake.addState, Modal.bandInitial, Modal.bandLimb,
      Modal.unitInitial]

@[simp] theorem installHeight_height_limbs (before : Feedback.ImpulseEndpoint) (a b : Modal.PhaseLimbs) :
    (installHeight before a b).state.rational.height = before.state.rational.height + a ∧
    (installHeight before a b).state.inverseRootTwo.height = before.state.inverseRootTwo.height + b := by
  constructor <;> funext m ph <;>
    simp [installHeight, Wake.SplitState.add, Wake.addState, Modal.bandInitial, Modal.bandLimb,
      Modal.unitInitial]

theorem installHeight_velocity (before : Feedback.ImpulseEndpoint) (a b : Modal.PhaseLimbs)
    (p : Parameters) (order : Projection.Order) :
    (installHeight before a b).velocity p order = before.velocity p order := by
  simp only [Feedback.ImpulseEndpoint.velocity, Wake.physicalRate, installHeight_velocity_limbs]

theorem installHeight_surface (before : Feedback.ImpulseEndpoint) (a b : Modal.PhaseLimbs)
    (p : Parameters) (x : Horizontal) :
    Wake.surface p (installHeight before a b).state x - Wake.surface p before.state x =
      Wake.surface p (Modal.bandInitial a b) x := by
  unfold installHeight
  rw [Wake.surface_add, add_sub_cancel_left]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
