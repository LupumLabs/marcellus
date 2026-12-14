import Navier.Spatial.Observation
import Navier.Endpoint.Exposure
import Navier.Verification.SpatialObservation

/-! Physical probe bounds retain the actual returned-field owner and numerical charge. -/

namespace Navier.Verification.SpatialTransport

open NavierSource NavierSource.hybrid
open Navier.SourceProofs Navier.Endpoint ReferenceHistory
open scoped NNReal

variable [PublicTypes]

noncomputable section

theorem post {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (domain : Spatial.Domain) (returned : Post source owner) (constant : ℝ≥0)
    (reference : Endpoint.State ring) (initialRadius : ℝ≥0)
    (prior : (SpatialObservation.grid domain ring).ObservationBound constant
      source.val.real reference initialRadius) :
    (SpatialObservation.grid domain ring).ObservationBound constant returned.target.val.real
      (ring.endpoint returned.trace.elapsed reference) (initialRadius + returned.trace.radius) := by
  have numerical : (SpatialObservation.grid domain ring).ObservationBound constant
      returned.target.val.real (ring.endpoint returned.trace.elapsed source.val.real) returned.trace.radius :=
    Spatial.Grid.ObservationBound.of_amount returned.trace.error
  have propagated := prior.transport (ring.exposure returned.trace.elapsed)
  change (SpatialObservation.grid domain ring).ObservationBound constant
    ((ring.exposure returned.trace.elapsed).flow ring.cells source.val.real)
    ((ring.exposure returned.trace.elapsed).flow ring.cells reference) initialRadius at propagated
  rw [← ring.endpoint_eq_flow, ← ring.endpoint_eq_flow] at propagated
  simpa only [add_comm] using numerical.triangle propagated

variable [PublicOperations]

theorem ofRun {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (domain : Spatial.Domain)
    (run : Caller.Run plan initial policy.val returned) (evidence : Evidence (ring := ring) run)
    (source : FieldAt ring initial) (constant : ℝ≥0) (reference : Endpoint.State ring)
    (initialRadius : ℝ≥0)
    (prior : (SpatialObservation.grid domain ring).ObservationBound constant
      source.val.real reference initialRadius) :
    (SpatialObservation.grid domain ring).ObservationBound constant
      (Evidence.post run evidence source).target.val.real
      (ring.endpoint (Evidence.duration run evidence) reference)
      (initialRadius + Evidence.radius run evidence) := by
  have bound := post domain (Evidence.post run evidence source) constant reference initialRadius prior
  rwa [Evidence.post_elapsed, Evidence.post_radius] at bound

end
end Navier.Verification.SpatialTransport

/-- info: 'Navier.Verification.SpatialTransport.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SpatialTransport.post

/-- info: 'Navier.Verification.SpatialTransport.ofRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.SpatialTransport.ofRun
