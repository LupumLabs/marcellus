import Navier.Verification.ReferenceComposition

/-! Physical traces are indexed by the actual public owners and installed buffers. -/

namespace Navier.Verification.ReferenceHistory

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs Navier.Endpoint
open scoped NNReal

variable [PublicTypes]

noncomputable section

abbrev FieldAt (ring : Ring) (owner : Caller.Owner) :=
  { field : Field ring // field.input = Construction.buffer owner.1.state }

theorem field_unique {ring : Ring} {owner : Caller.Owner} (left right : FieldAt ring owner) : left = right :=
  Subtype.ext (Field.ext (left.property.trans right.property.symm))

structure Post {ring : Ring} {initial : Caller.Owner} (source : FieldAt ring initial) (owner : Caller.Owner) where
  target : FieldAt ring owner
  trace : Trace ring source.val.real target.val.real

def Post.identity {ring : Ring} {initial : Caller.Owner} (source : FieldAt ring initial) : Post source initial :=
  ⟨source, .nil _⟩

def Post.append {ring : Ring} {initial middle owner : Caller.Owner} {source : FieldAt ring initial}
    (first : Post source middle) (second : Post first.target owner) : Post source owner :=
  ⟨second.target, first.trace.append second.trace⟩

theorem Post.append_elapsed {ring : Ring} {initial middle owner : Caller.Owner} {source : FieldAt ring initial}
    (first : Post source middle) (second : Post first.target owner) :
    (first.append second).trace.elapsed = first.trace.elapsed + second.trace.elapsed :=
  first.trace.append_elapsed second.trace

theorem Post.append_radius {ring : Ring} {initial middle owner : Caller.Owner} {source : FieldAt ring initial}
    (first : Post source middle) (second : Post first.target owner) :
    (first.append second).trace.radius = first.trace.radius + second.trace.radius :=
  first.trace.append_radius second.trace

def Post.refused {ring : Ring} {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {error : HybridError} (source : FieldAt ring initial) (refused : PublicReturn.Refused initial policy (error, owner)) :
    Post source owner := by
  have unchanged := refused.checked.evidence.frame.state
  change owner.1.state = initial.1.state at unchanged
  exact ⟨⟨source.val, by rw [unchanged]; exact source.property⟩, .nil _⟩

theorem Post.refused_elapsed {ring : Ring} {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {error : HybridError} (source : FieldAt ring initial) (refused : PublicReturn.Refused initial policy (error, owner)) :
    (Post.refused source refused).trace.elapsed = 0 := rfl

theorem Post.refused_radius {ring : Ring} {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {error : HybridError} (source : FieldAt ring initial) (refused : PublicReturn.Refused initial policy (error, owner)) :
    (Post.refused source refused).trace.radius = 0 := rfl

theorem Post.error {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (post : Post source owner) (reference : Endpoint.State ring) (radius : ℝ≥0)
    (within : distance source.val.real reference ≤ radius) :
    distance post.target.val.real (ring.endpoint post.trace.elapsed reference) ≤ radius + post.trace.radius :=
  post.trace.propagates reference radius within

theorem Post.reference_inventory {ring : Ring} {initial owner : Caller.Owner} {source : FieldAt ring initial}
    (post : Post source owner) (reference : Endpoint.State ring) :
    (∑ i, ring.endpoint post.trace.elapsed reference i) = ∑ i, reference i :=
  ring.endpoint_mass _ _

variable [PublicOperations]

/-- Endpoint accuracy is supplied separately from the actual checked installation. -/
structure Local (ring : Ring) (policy : Policy.AdmittedPolicy) (initial owner : Caller.Owner)
    (target : F64) (value : Caller.Value) where
  contact : ObservedCaller.Contact initial policy value owner
  bound : ReferenceContact.Bound contact target ring
  radius : ℝ≥0
  within : bound.request.error ≤ radius

def Local.duration {ring : Ring} {policy : Policy.AdmittedPolicy} {initial owner : Caller.Owner}
    {target : F64} {value : Caller.Value} (accepted : Local ring policy initial owner target value) : ℝ≥0 :=
  ⟨accepted.bound.request.duration, by exact_mod_cast le_of_lt accepted.bound.request.duration_positive⟩

def Local.post {ring : Ring} {policy : Policy.AdmittedPolicy} {initial owner : Caller.Owner}
    {target : F64} {value : Caller.Value} (accepted : Local ring policy initial owner target value)
    (source : FieldAt ring initial) : Post source owner := by
  have same : source.val = accepted.bound.request.source :=
    Field.ext (source.property.trans accepted.bound.source_input.symm)
  refine ⟨⟨accepted.bound.request.candidate, accepted.bound.candidate_input⟩,
    .cons ⟨accepted.duration, accepted.radius, ?_⟩ (.nil _)⟩
  rw [same]
  exact accepted.within

theorem Local.post_elapsed {ring : Ring} {policy : Policy.AdmittedPolicy} {initial owner : Caller.Owner}
    {target : F64} {value : Caller.Value} (accepted : Local ring policy initial owner target value)
    (source : FieldAt ring initial) : (accepted.post source).trace.elapsed = accepted.duration := by
  simp [Local.post, Trace.elapsed]

theorem Local.post_radius {ring : Ring} {policy : Policy.AdmittedPolicy} {initial owner : Caller.Owner}
    {target : F64} {value : Caller.Value} (accepted : Local ring policy initial owner target value)
    (source : FieldAt ring initial) : (accepted.post source).trace.radius = accepted.radius := by
  simp [Local.post, Trace.radius]

def Following (ring : Ring) (policy : Policy.AdmittedPolicy) (initial : Caller.Owner) (target : F64)
    (returned : Caller.Decision × Caller.Owner) : Type :=
  match returned.1 with
  | .Ok value => Local ring policy initial returned.2 target value
  | .Err _ => PUnit

def Following.post {ring : Ring} {policy : Policy.AdmittedPolicy} {initial : Caller.Owner} {target : F64}
    {returned : Caller.Decision × Caller.Owner} (evidence : Following ring policy initial target returned)
    (source : FieldAt ring initial) (actual : Caller.call initial target policy.val = ok returned) :
    Post source returned.2 := by
  rcases returned with ⟨decision, owner⟩
  cases decision with
  | Ok value => exact Local.post evidence source
  | Err error =>
    exact Post.refused source (ObservedCaller.localEvidence initial target policy (.Err error, owner) actual)

def Following.duration {ring : Ring} {policy : Policy.AdmittedPolicy} {initial : Caller.Owner} {target : F64}
    {returned : Caller.Decision × Caller.Owner} (evidence : Following ring policy initial target returned) : ℝ≥0 := by
  rcases returned with ⟨decision, owner⟩
  cases decision with
  | Ok _ => exact Local.duration evidence
  | Err _ => exact 0

def Following.radius {ring : Ring} {policy : Policy.AdmittedPolicy} {initial : Caller.Owner} {target : F64}
    {returned : Caller.Decision × Caller.Owner} (evidence : Following ring policy initial target returned) : ℝ≥0 := by
  rcases returned with ⟨decision, owner⟩
  cases decision with
  | Ok _ => exact Local.radius evidence
  | Err _ => exact 0

theorem Following.post_elapsed {ring : Ring} {policy : Policy.AdmittedPolicy} {initial : Caller.Owner} {target : F64}
    {returned : Caller.Decision × Caller.Owner} (evidence : Following ring policy initial target returned)
    (source : FieldAt ring initial) (actual : Caller.call initial target policy.val = ok returned) :
    (evidence.post source actual).trace.elapsed = evidence.duration := by
  rcases returned with ⟨decision, owner⟩
  cases decision with
  | Ok value => exact Local.post_elapsed evidence source
  | Err error => rfl

theorem Following.post_radius {ring : Ring} {policy : Policy.AdmittedPolicy} {initial : Caller.Owner} {target : F64}
    {returned : Caller.Decision × Caller.Owner} (evidence : Following ring policy initial target returned)
    (source : FieldAt ring initial) (actual : Caller.call initial target policy.val = ok returned) :
    (evidence.post source actual).trace.radius = evidence.radius := by
  rcases returned with ⟨decision, owner⟩
  cases decision with
  | Ok value => exact Local.post_radius evidence source
  | Err error => rfl

def Evidence {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {returned : Caller.Returned} : Caller.Run plan initial policy.val returned → Type
  | .refused _ => PUnit
  | .stopped (value := value) (middle := middle) _ _ => Local ring policy initial middle plan.first value
  | .continued (value := value) (middle := middle) (second := second) _ _ _ =>
    Local ring policy initial middle plan.first value ×
      Following ring policy middle (Caller.selected plan value.2 middle) second

def Evidence.post {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (source : FieldAt ring initial) : Post source returned.2 := by
  cases run with
  | @refused error owner actual =>
    exact Post.refused source (ObservedCaller.localEvidence initial plan.first policy (.Err error, owner) actual)
  | stopped _ _ => exact Local.post evidence source
  | continued _ _ actual =>
    let first := evidence.1.post source
    exact first.append (Following.post evidence.2 first.target actual)

def Evidence.duration {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) : ℝ≥0 :=
  match run with
  | .refused _ => 0
  | .stopped _ _ => Local.duration evidence
  | .continued _ _ _ => evidence.1.duration + Following.duration evidence.2

def Evidence.radius {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) : ℝ≥0 :=
  match run with
  | .refused _ => 0
  | .stopped _ _ => Local.radius evidence
  | .continued _ _ _ => evidence.1.radius + Following.radius evidence.2

theorem Evidence.post_elapsed {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (source : FieldAt ring initial) :
    (Evidence.post run evidence source).trace.elapsed = Evidence.duration run evidence := by
  cases run with
  | refused _ => rfl
  | stopped _ _ => exact Local.post_elapsed evidence source
  | continued _ _ actual =>
    exact (Post.append_elapsed _ _).trans
      (congrArg₂ (· + ·) (evidence.1.post_elapsed source) (Following.post_elapsed evidence.2 _ actual))

theorem Evidence.post_radius {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (source : FieldAt ring initial) :
    (Evidence.post run evidence source).trace.radius = Evidence.radius run evidence := by
  cases run with
  | refused _ => rfl
  | stopped _ _ => exact Local.post_radius evidence source
  | continued _ _ actual =>
    exact (Post.append_radius _ _).trans
      (congrArg₂ (· + ·) (evidence.1.post_radius source) (Following.post_radius evidence.2 _ actual))

theorem Evidence.error {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (source : FieldAt ring initial)
    (reference : Endpoint.State ring) (radius : ℝ≥0) (within : distance source.val.real reference ≤ radius) :
    distance (Evidence.post run evidence source).target.val.real
      (ring.endpoint (Evidence.duration run evidence) reference) ≤ radius + Evidence.radius run evidence := by
  have bound := (Evidence.post run evidence source).error reference radius within
  rwa [Evidence.post_elapsed, Evidence.post_radius] at bound

end
end Navier.Verification.ReferenceHistory

/-- info: 'Navier.Verification.ReferenceHistory.FieldAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.FieldAt

/-- info: 'Navier.Verification.ReferenceHistory.field_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.field_unique

/-- info: 'Navier.Verification.ReferenceHistory.Post.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.identity

/-- info: 'Navier.Verification.ReferenceHistory.Post.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.append

/-- info: 'Navier.Verification.ReferenceHistory.Post.append_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.append_elapsed

/-- info: 'Navier.Verification.ReferenceHistory.Post.append_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.append_radius

/-- info: 'Navier.Verification.ReferenceHistory.Post.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.refused

/-- info: 'Navier.Verification.ReferenceHistory.Post.refused_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.refused_elapsed

/-- info: 'Navier.Verification.ReferenceHistory.Post.refused_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.refused_radius

/-- info: 'Navier.Verification.ReferenceHistory.Post.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.error

/-- info: 'Navier.Verification.ReferenceHistory.Post.reference_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Post.reference_inventory

/-- info: 'Navier.Verification.ReferenceHistory.Local.duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Local.duration

/-- info: 'Navier.Verification.ReferenceHistory.Local.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Local.post

/-- info: 'Navier.Verification.ReferenceHistory.Local.post_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Local.post_elapsed

/-- info: 'Navier.Verification.ReferenceHistory.Local.post_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Local.post_radius

/-- info: 'Navier.Verification.ReferenceHistory.Following' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Following

/-- info: 'Navier.Verification.ReferenceHistory.Following.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Following.post

/-- info: 'Navier.Verification.ReferenceHistory.Following.duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Following.duration

/-- info: 'Navier.Verification.ReferenceHistory.Following.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Following.radius

/-- info: 'Navier.Verification.ReferenceHistory.Following.post_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Following.post_elapsed

/-- info: 'Navier.Verification.ReferenceHistory.Following.post_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Following.post_radius

/-- info: 'Navier.Verification.ReferenceHistory.Evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Evidence

/-- info: 'Navier.Verification.ReferenceHistory.Evidence.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Evidence.post

/-- info: 'Navier.Verification.ReferenceHistory.Evidence.duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Evidence.duration

/-- info: 'Navier.Verification.ReferenceHistory.Evidence.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Evidence.radius

/-- info: 'Navier.Verification.ReferenceHistory.Evidence.post_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Evidence.post_elapsed

/-- info: 'Navier.Verification.ReferenceHistory.Evidence.post_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Evidence.post_radius

/-- info: 'Navier.Verification.ReferenceHistory.Evidence.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceHistory.Evidence.error
