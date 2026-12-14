import Navier.Endpoint.Trace
import Navier.Verification.ReferenceContact

/-! Local accuracy premises bind to the actual installed fields and compose along their common owner. -/

namespace Navier.Verification.ReferenceComposition

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid
open Navier.SourceProofs Navier.Endpoint ReferenceContact
open scoped NNReal

variable [PublicTypes] [PublicOperations]

noncomputable section

def step {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : Bound contact target ring) (radius : ℝ≥0) (within : bound.request.error ≤ radius) :
    Endpoint.Step bound.request.source.real bound.request.candidate.real where
  duration := ⟨bound.request.duration, by exact_mod_cast le_of_lt bound.request.duration_positive⟩
  radius := radius
  within := within

theorem source_at_installation {initial middle owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {firstValue secondValue : Caller.Value}
    {firstContact : ObservedCaller.Contact initial policy firstValue middle}
    {secondContact : ObservedCaller.Contact middle policy secondValue owner}
    {firstTarget secondTarget : F64} {ring : Ring}
    (first : Bound firstContact firstTarget ring) (second : Bound secondContact secondTarget ring) :
    first.request.candidate.real = second.request.source.real := by
  ext i
  rfl

def pair {initial middle owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {firstValue secondValue : Caller.Value}
    {firstContact : ObservedCaller.Contact initial policy firstValue middle}
    {secondContact : ObservedCaller.Contact middle policy secondValue owner}
    {firstTarget secondTarget : F64} {ring : Ring}
    (first : Bound firstContact firstTarget ring) (second : Bound secondContact secondTarget ring)
    (firstRadius secondRadius : ℝ≥0)
    (firstWithin : first.request.error ≤ firstRadius) (secondWithin : second.request.error ≤ secondRadius) :
    Trace ring first.request.source.real second.request.candidate.real := by
  have next : Endpoint.Step first.request.candidate.real second.request.candidate.real :=
    step second secondRadius secondWithin
  exact .cons (step first firstRadius firstWithin) (.cons next (.nil _))

theorem pair_error {initial middle owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {firstValue secondValue : Caller.Value}
    {firstContact : ObservedCaller.Contact initial policy firstValue middle}
    {secondContact : ObservedCaller.Contact middle policy secondValue owner}
    {firstTarget secondTarget : F64} {ring : Ring}
    (first : Bound firstContact firstTarget ring) (second : Bound secondContact secondTarget ring)
    (firstRadius secondRadius : ℝ≥0)
    (firstWithin : first.request.error ≤ firstRadius) (secondWithin : second.request.error ≤ secondRadius) :
    distance second.request.candidate.real
      (ring.endpoint ((first.request.duration : ℝ) + second.request.duration) first.request.source.real) ≤
        firstRadius + secondRadius := by
  have bound := (pair first second firstRadius secondRadius firstWithin secondWithin).error
  change distance second.request.candidate.real
    (ring.endpoint ((first.request.duration : ℝ) + ((second.request.duration : ℝ) + 0))
      first.request.source.real) ≤ (firstRadius : ℝ) + ((secondRadius : ℝ) + 0) at bound
  simpa only [add_zero] using bound

def next_bound {initial middle owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {firstValue secondValue : Caller.Value}
    {firstContact : ObservedCaller.Contact initial policy firstValue middle}
    {firstTarget : F64} {ring : Ring} (first : Bound firstContact firstTarget ring)
    (contact : ObservedCaller.Contact middle policy secondValue owner) (target : F64)
    (actual : Caller.call middle target policy.val = ok (.Ok secondValue, owner)) : Bound contact target ring := by
  let admitted := Operator.matches_admitted first.installed_operator
  have same : admitted.ring = ring := Operator.matches_unique admitted.matches first.installed_operator
  have bound := ReferenceContact.of_success contact target admitted actual
  rw [same] at bound
  exact bound

def followed_bound {plan : continuation.DelayPlan} {initial middle owner : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {firstValue secondValue : Caller.Value} {ring : Ring}
    (followed : ObservedCaller.Followed plan initial policy firstValue middle (.Ok secondValue, owner))
    (first : Bound followed.contact plan.first ring) :
    Bound (ObservedCaller.contact middle owner (if followed.exact.val then plan.exact else plan.inexact)
      policy secondValue followed.next) (if followed.exact.val then plan.exact else plan.inexact) ring :=
  next_bound first _ _ followed.next

theorem refusal_preserves_candidate {plan : continuation.DelayPlan} {initial middle owner : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {firstValue : Caller.Value} {error : HybridError} {ring : Ring}
    (followed : ObservedCaller.Followed plan initial policy firstValue middle (.Err error, owner))
    (first : Bound followed.contact plan.first ring) :
    Construction.buffer owner.1.state = first.request.candidate.input := by
  have unchanged := followed.result.checked.evidence.frame.state
  change owner.1.state = middle.1.state at unchanged
  rw [unchanged]
  rfl

end
end Navier.Verification.ReferenceComposition

/-- info: 'Navier.Verification.ReferenceComposition.source_at_installation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceComposition.source_at_installation

/-- info: 'Navier.Verification.ReferenceComposition.pair_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceComposition.pair_error

/-- info: 'Navier.Verification.ReferenceComposition.refusal_preserves_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceComposition.refusal_preserves_candidate

/-- info: 'Navier.Verification.ReferenceComposition.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceComposition.step

/-- info: 'Navier.Verification.ReferenceComposition.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceComposition.pair

/-- info: 'Navier.Verification.ReferenceComposition.next_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceComposition.next_bound

/-- info: 'Navier.Verification.ReferenceComposition.followed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceComposition.followed_bound
