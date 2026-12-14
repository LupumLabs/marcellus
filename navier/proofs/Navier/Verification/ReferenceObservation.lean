import Navier.Endpoint.Probe
import Navier.Endpoint.Threshold
import Navier.Verification.ReferenceHistory

/-! Readout enclosures remain indexed by the actual returned owner's field. -/

namespace Navier.Verification.ReferenceObservation

open NavierSource NavierSource.hybrid
open Navier.SourceProofs Navier.Endpoint ReferenceHistory
open scoped NNReal NNRat

variable [PublicTypes]

noncomputable section

def enclose {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (post : Post source owner) (probe : Probe ring.cells) (reading : Reading probe post.target.val)
    (reference : Endpoint.State ring) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) * (initialRadius + post.trace.radius) ≤ radius) :
    ObservationEnclosure (probe.observe (ring.endpoint post.trace.elapsed reference)) where
  window := ⟨reading.value, radius⟩
  contains := (reading.transfer _ _ (post.error reference initialRadius within)).trans covers

theorem enclose_center {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (post : Post source owner) (probe : Probe ring.cells) (reading : Reading probe post.target.val)
    (reference : Endpoint.State ring) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) * (initialRadius + post.trace.radius) ≤ radius) :
    (enclose post probe reading reference initialRadius within radius covers).window.center = reading.value := rfl

theorem enclose_input {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (post : Post source owner) : post.target.val.input = Construction.buffer owner.1.state := post.target.property

theorem refused_error {ring : Ring} {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {error : HybridError} (source : FieldAt ring initial) (refused : PublicReturn.Refused initial policy (error, owner))
    (probe : Probe ring.cells) (reading : Reading probe (Post.refused source refused).target.val)
    (reference : Endpoint.State ring) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) :
    |(reading.value : ℝ) - probe.observe reference| ≤
      (reading.error : ℝ) + (probe.bound : ℝ) * initialRadius := by
  have bound := reading.transfer _ _ ((Post.refused source refused).error reference initialRadius within)
  simpa only [Post.refused_elapsed, Post.refused_radius, NNReal.coe_zero, add_zero,
    ring.endpoint_zero] using bound

/-- Reference mass is conserved, so coefficient error is charged once at the observed cut. -/
def encloseCoefficients {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (post : Post source owner) (probe : Probe ring.cells) (reading : Reading probe post.target.val)
    (target : Fin ring.cells → ℝ) (coefficients : CoefficientApproximation probe target)
    (reference : Endpoint.State ring) (nonnegative : ∀ i, 0 ≤ reference i) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) * (initialRadius + post.trace.radius) +
      (coefficients.error : ℝ) * ∑ i, reference i ≤ radius) :
    ObservationEnclosure (∑ i, target i * ring.endpoint post.trace.elapsed reference i) where
  window := ⟨reading.value, radius⟩
  contains := by
    have bound := reading.transfer_coefficients target coefficients _
      (ring.endpoint_nonnegative post.trace.elapsed post.trace.elapsed.property reference nonnegative)
      _ (post.error reference initialRadius within)
    rw [ring.endpoint_mass] at bound
    exact bound.trans covers

theorem encloseCoefficients_center {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (post : Post source owner) (probe : Probe ring.cells) (reading : Reading probe post.target.val)
    (target : Fin ring.cells → ℝ) (coefficients : CoefficientApproximation probe target)
    (reference : Endpoint.State ring) (nonnegative : ∀ i, 0 ≤ reference i) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) * (initialRadius + post.trace.radius) +
      (coefficients.error : ℝ) * ∑ i, reference i ≤ radius) :
    (encloseCoefficients post probe reading target coefficients reference nonnegative initialRadius
      within radius covers).window.center = reading.value := rfl

theorem refused_coefficients_error {ring : Ring} {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {error : HybridError} (source : FieldAt ring initial) (refused : PublicReturn.Refused initial policy (error, owner))
    (probe : Probe ring.cells) (reading : Reading probe (Post.refused source refused).target.val)
    (target : Fin ring.cells → ℝ) (coefficients : CoefficientApproximation probe target)
    (reference : Endpoint.State ring) (nonnegative : ∀ i, 0 ≤ reference i) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) :
    |(reading.value : ℝ) - ∑ i, target i * reference i| ≤
      (reading.error : ℝ) + (probe.bound : ℝ) * initialRadius +
        (coefficients.error : ℝ) * ∑ i, reference i := by
  have retained := (Post.refused source refused).error reference initialRadius within
  simp only [Post.refused_elapsed, Post.refused_radius, NNReal.coe_zero, add_zero,
    ring.endpoint_zero] at retained
  exact reading.transfer_coefficients target coefficients reference nonnegative initialRadius retained

variable [PublicOperations]

def ofRun {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (source : FieldAt ring initial) (probe : Probe ring.cells)
    (reading : Reading probe (Evidence.post run evidence source).target.val)
    (reference : Endpoint.State ring) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) *
      (initialRadius + Evidence.radius run evidence) ≤ radius) :
    ObservationEnclosure (probe.observe (ring.endpoint (Evidence.duration run evidence) reference)) where
  window := ⟨reading.value, radius⟩
  contains := (reading.transfer _ _ (Evidence.error run evidence source reference initialRadius within)).trans covers

theorem ofRun_input {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (source : FieldAt ring initial) :
    (Evidence.post run evidence source).target.val.input = Construction.buffer returned.2.1.state :=
  (Evidence.post run evidence source).target.property

def ofRunCoefficients {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (source : FieldAt ring initial) (probe : Probe ring.cells)
    (reading : Reading probe (Evidence.post run evidence source).target.val)
    (target : Fin ring.cells → ℝ) (coefficients : CoefficientApproximation probe target)
    (reference : Endpoint.State ring) (nonnegative : ∀ i, 0 ≤ reference i) (initialRadius : ℝ≥0)
    (within : distance source.val.real reference ≤ initialRadius) (radius : ℚ≥0)
    (covers : (reading.error : ℝ) + (probe.bound : ℝ) *
      (initialRadius + Evidence.radius run evidence) + (coefficients.error : ℝ) * ∑ i, reference i ≤ radius) :
    ObservationEnclosure (∑ i, target i * ring.endpoint (Evidence.duration run evidence) reference i) where
  window := ⟨reading.value, radius⟩
  contains := by
    have bound := reading.transfer_coefficients target coefficients _
      (ring.endpoint_nonnegative (Evidence.duration run evidence) (Evidence.duration run evidence).property
        reference nonnegative) _ (Evidence.error run evidence source reference initialRadius within)
    rw [ring.endpoint_mass] at bound
    exact bound.trans covers

end
end Navier.Verification.ReferenceObservation

/-- info: 'Navier.Verification.ReferenceObservation.enclose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.enclose

/-- info: 'Navier.Verification.ReferenceObservation.enclose_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.enclose_center

/-- info: 'Navier.Verification.ReferenceObservation.enclose_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.enclose_input

/-- info: 'Navier.Verification.ReferenceObservation.refused_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.refused_error

/-- info: 'Navier.Verification.ReferenceObservation.ofRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.ofRun

/-- info: 'Navier.Verification.ReferenceObservation.ofRun_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.ofRun_input

/-- info: 'Navier.Verification.ReferenceObservation.encloseCoefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.encloseCoefficients

/-- info: 'Navier.Verification.ReferenceObservation.encloseCoefficients_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.encloseCoefficients_center

/-- info: 'Navier.Verification.ReferenceObservation.ofRunCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.ofRunCoefficients

/-- info: 'Navier.Verification.ReferenceObservation.refused_coefficients_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceObservation.refused_coefficients_error
