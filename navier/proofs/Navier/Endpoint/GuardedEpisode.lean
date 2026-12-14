import Navier.Endpoint.PolygonGuard
import Navier.Endpoint.HybridTrace

/-! A finite declared stop-only policy at one already-closed mathematical cut.
The manifest defines this policy's required boundaries. Native preparation,
source binding, installation and completeness for another model are separate premises. -/

namespace Navier.Endpoint.GuardedEpisode

set_option autoImplicit false

open Set
open scoped NNReal

noncomputable section

variable {ring : Ring} {domain : Spatial.Domain}

def field (cut : Hybrid.Cut ring domain) : State ring :=
  match cut with
  | .present values _ => values
  | .released values => values
  | .initiallyAbsent values => values

def fieldRadius (grade : Hybrid.Grade) : ℝ≥0 :=
  match grade with
  | .present radius _ => radius
  | .released radius => radius
  | .initiallyAbsent radius => radius

theorem related_field {source reference : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    (related : Hybrid.Related source reference grade) :
    distance (field source) (field reference) ≤ fieldRadius grade := by
  cases source <;> cases reference <;> cases grade <;>
    simp_all [Hybrid.Related, field, fieldRadius]

theorem field_delay (reference : Hybrid.Cut ring domain) (velocity : ℝ) (duration : ℝ≥0) :
    field (reference.delay velocity duration) = ring.endpoint duration (field reference) := by
  cases reference <;> rfl

/-- All members are compatible with this same source and inherited grade.
The caller supplies the common closed-cut interpretation; `Hybrid.Cut` has no native clock. -/
structure SourceFamily (source : Hybrid.Cut ring domain) (grade : Hybrid.Grade) where
  members : Set (Hybrid.Cut ring domain)
  nonempty : members.Nonempty
  related : ∀ reference ∈ members, Hybrid.Related source reference grade

structure Boundary (ring : Ring) where
  cell : Fin ring.cells
  threshold : ℝ

/-- This finite immutable manifest defines only the declared stop-only policy. -/
structure Policy (ring : Ring) where
  entries : List (Boundary ring)
  nonempty : entries ≠ []

def Policy.Active (policy : Policy ring) (reference : Hybrid.Cut ring domain) : Prop :=
  ∃ entry ∈ policy.entries, entry.threshold ≤ field reference entry.cell

def Policy.InitiallyClear (policy : Policy ring) (members : Set (Hybrid.Cut ring domain)) : Prop :=
  ∀ reference ∈ members, ¬policy.Active reference

/-- A clear cut takes the identity initial closure; an active cut admits no continuation. -/
def Policy.InitialClosure (policy : Policy ring) (reference closed : Hybrid.Cut ring domain) : Prop :=
  closed = reference ∧ ¬policy.Active reference

def Policy.Absent (policy : Policy ring) (members : Set (Hybrid.Cut ring domain))
    (velocity : ℝ) (duration : ℝ≥0) : Prop :=
  ∀ reference ∈ members, ∀ time : ℝ≥0, time ≤ duration →
    ¬policy.Active (reference.delay velocity time)

theorem Policy.active_delay_zero (policy : Policy ring) (reference : Hybrid.Cut ring domain)
    (velocity : ℝ) : policy.Active (reference.delay velocity 0) ↔ policy.Active reference := by
  simp only [Active, field_delay, NNReal.coe_zero, ring.endpoint_zero]

theorem Policy.absent_initiallyClear (policy : Policy ring) (members : Set (Hybrid.Cut ring domain))
    (velocity : ℝ) (duration : ℝ≥0) (absent : policy.Absent members velocity duration) :
    policy.InitiallyClear members := by
  intro reference member
  exact (policy.active_delay_zero reference velocity).not.mp
    (absent reference member 0 zero_le)

theorem Policy.absent_zero_iff (policy : Policy ring) (members : Set (Hybrid.Cut ring domain))
    (velocity : ℝ) : policy.Absent members velocity 0 ↔ policy.InitiallyClear members := by
  constructor
  · exact policy.absent_initiallyClear members velocity 0
  · intro clear reference member time within
    have zero : time = 0 := le_antisymm within zero_le
    subst time
    exact (policy.active_delay_zero reference velocity).not.mpr (clear reference member)

theorem Policy.identity_initialClosure (policy : Policy ring) (members : Set (Hybrid.Cut ring domain))
    (clear : policy.InitiallyClear members) :
    ∀ reference ∈ members, policy.InitialClosure reference reference := by
  intro reference member
  exact ⟨rfl, clear reference member⟩

/-- The polygon is an analysis path starting at the actual source field. Its last node
need not be the candidate; candidate accuracy is supplied separately below. -/
structure IntervalEvidence (policy : Policy ring) {source : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} (family : SourceFamily source grade) (duration : ℝ≥0) where
  last : State ring
  chain : PolygonChain ring (field source) last
  nonempty : 0 < chain.length
  elapsed : chain.elapsed = duration
  guarded : ∀ entry ∈ policy.entries,
    chain.CellGuarded entry.cell (fieldRadius grade) entry.threshold

theorem IntervalEvidence.duration_positive {policy : Policy ring}
    {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    {family : SourceFamily source grade} {duration : ℝ≥0}
    (evidence : IntervalEvidence policy family duration) : 0 < (duration : ℝ) := by
  rw [← evidence.elapsed]
  exact evidence.chain.elapsed_positive_iff.mpr evidence.nonempty

theorem IntervalEvidence.fields_below {policy : Policy ring}
    {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    {family : SourceFamily source grade} {duration : ℝ≥0}
    (evidence : IntervalEvidence policy family duration) :
    ∀ reference ∈ family.members, ∀ time ∈ Icc 0 (duration : ℝ),
      ∀ entry ∈ policy.entries,
        ring.endpoint time (field reference) entry.cell < entry.threshold := by
  intro reference member time within entry declared
  apply evidence.chain.cell_below evidence.nonempty (field reference) (fieldRadius grade)
    entry.cell entry.threshold (related_field (family.related reference member))
    (evidence.guarded entry declared) time
  simpa only [evidence.elapsed] using within

theorem IntervalEvidence.absent {policy : Policy ring}
    {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    {family : SourceFamily source grade} {duration : ℝ≥0}
    (evidence : IntervalEvidence policy family duration) (velocity : ℝ) :
    policy.Absent family.members velocity duration := by
  intro reference member time within active
  obtain ⟨entry, declared, reached⟩ := active
  have below := evidence.fields_below reference member time
    ⟨time.property, by exact_mod_cast within⟩ entry declared
  rw [field_delay] at reached
  exact (not_le.mpr below) reached

theorem IntervalEvidence.initialClosure {policy : Policy ring}
    {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    {family : SourceFamily source grade} {duration : ℝ≥0}
    (evidence : IntervalEvidence policy family duration) :
    ∀ reference ∈ family.members, policy.InitialClosure reference reference := by
  exact policy.identity_initialClosure family.members
    (policy.absent_initiallyClear family.members 0 duration (evidence.absent 0))

theorem field_extension (reference : Hybrid.Cut ring domain) :
    Continuous (fun time : ℝ => ring.endpoint time (field reference)) ∧
      ring.endpoint 0 (field reference) = field reference ∧
      ∀ time : ℝ, HasDerivAt (fun t : ℝ => ring.endpoint t (field reference))
        (ring.generator (ring.endpoint time (field reference))) time := by
  exact ⟨continuous_iff_continuousAt.mpr fun time =>
    (ring.endpoint_ode time (field reference)).continuousAt,
    ring.endpoint_zero (field reference), fun time => ring.endpoint_ode time (field reference)⟩

/-- Accuracy names the actual candidate and the same duration as the guard evidence. -/
def DelayAccuracy (source candidate : Hybrid.Cut ring domain) (velocity : ℝ)
    (duration localField localMotion : ℝ≥0) : Prop :=
  match source, candidate with
  | .present values point, .present candidateValues candidatePoint =>
      distance candidateValues (ring.endpoint duration values) ≤ localField ∧
        dist candidatePoint (Hybrid.advect point velocity duration) ≤ localMotion
  | .released values, .released candidateValues =>
      distance candidateValues (ring.endpoint duration values) ≤ localField
  | .initiallyAbsent values, .initiallyAbsent candidateValues =>
      distance candidateValues (ring.endpoint duration values) ≤ localField
  | _, _ => False

theorem DelayAccuracy.preserves {source candidate reference : Hybrid.Cut ring domain}
    {grade : Hybrid.Grade} {velocity : ℝ} {duration localField localMotion : ℝ≥0}
    (accuracy : DelayAccuracy source candidate velocity duration localField localMotion)
    (related : Hybrid.Related source reference grade) :
    Hybrid.Related candidate (reference.delay velocity duration)
      (grade.delay domain localField localMotion) := by
  cases source <;> cases candidate <;> simp only [DelayAccuracy] at accuracy
  case present.present values point candidateValues candidatePoint =>
    exact (Hybrid.Step.presentDelay (stock := 0) duration localField localMotion
      accuracy.1 accuracy.2).preserves reference grade related
  case released.released values candidateValues =>
    have propagated := (Hybrid.Step.releasedDelay (stock := 0) (velocity := velocity)
      duration localField accuracy).preserves reference grade related
    cases grade <;> cases reference <;>
      simp_all only [Hybrid.Step.reference, Hybrid.Step.grade, Hybrid.Grade.delay,
        Hybrid.Cut.delay, Hybrid.Related]
  case initiallyAbsent.initiallyAbsent values candidateValues =>
    have propagated := (Hybrid.Step.absentDelay (stock := 0) (velocity := velocity)
      duration localField accuracy).preserves reference grade related
    cases grade <;> cases reference <;>
      simp_all only [Hybrid.Step.reference, Hybrid.Step.grade, Hybrid.Grade.delay,
        Hybrid.Cut.delay, Hybrid.Related]

/-- The installed candidate becomes the next source for the transported family,
with the inherited grade plus its independently checked local errors. -/
def SourceFamily.afterDelay {source candidate : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    (family : SourceFamily source grade) (velocity : ℝ)
    (duration localField localMotion : ℝ≥0)
    (accuracy : DelayAccuracy source candidate velocity duration localField localMotion) :
    SourceFamily candidate (grade.delay domain localField localMotion) where
  members := (fun reference => reference.delay velocity duration) '' family.members
  nonempty := family.nonempty.image _
  related := by
    rintro reference ⟨before, member, rfl⟩
    exact accuracy.preserves (family.related before member)

theorem IntervalEvidence.delay {policy : Policy ring}
    {source candidate : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    {family : SourceFamily source grade} {duration localField localMotion : ℝ≥0}
    (evidence : IntervalEvidence policy family duration) (velocity : ℝ)
    (accuracy : DelayAccuracy source candidate velocity duration localField localMotion) :
    policy.Absent family.members velocity duration ∧
      (∀ reference ∈ family.members, policy.InitialClosure reference reference) ∧
      ∀ reference ∈ family.members,
        Hybrid.Related candidate (reference.delay velocity duration)
          (grade.delay domain localField localMotion) := by
  refine ⟨evidence.absent velocity, evidence.initialClosure, ?_⟩
  intro reference member
  exact accuracy.preserves (family.related reference member)

/-- A checked reset carries the same family forward with the existing reset grade. -/
def SourceFamily.afterReset {values candidate : State ring} {point : Spatial.Position domain}
    {grade : Hybrid.Grade} (family : SourceFamily (.present values point) grade)
    (stock residual : ℝ≥0)
    (accuracy : distance candidate
      (((Hybrid.spatialGrid ring domain).barycentric point).reset stock values) ≤ residual) :
    SourceFamily (domain := domain) (.released candidate)
      (grade.release ring domain stock residual) where
  members := (fun reference => reference.release stock) '' family.members
  nonempty := family.nonempty.image _
  related := by
    rintro reference ⟨before, member, rfl⟩
    exact (Hybrid.Step.release (velocity := 0) residual accuracy).preserves before grade
      (family.related before member)

theorem reset_retains_inherited (inherited position stock residual : ℝ≥0) :
    fieldRadius ((Hybrid.Grade.present inherited position).release ring domain stock residual) =
      inherited + residual + Hybrid.resetCharge (Hybrid.spatialGrid ring domain) stock position := rfl

end
end Navier.Endpoint.GuardedEpisode

/-! Exact axiom reports for every public declaration in this module. -/

/-- info: 'Navier.Endpoint.GuardedEpisode.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.field

/-- info: 'Navier.Endpoint.GuardedEpisode.fieldRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.fieldRadius

/-- info: 'Navier.Endpoint.GuardedEpisode.related_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.related_field

/-- info: 'Navier.Endpoint.GuardedEpisode.field_delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.field_delay

/-- info: 'Navier.Endpoint.GuardedEpisode.SourceFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.SourceFamily

/-- info: 'Navier.Endpoint.GuardedEpisode.Boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Boundary

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.Active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.Active

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.InitiallyClear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.InitiallyClear

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.InitialClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.InitialClosure

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.Absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.Absent

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.active_delay_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.active_delay_zero

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.absent_initiallyClear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.absent_initiallyClear

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.absent_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.absent_zero_iff

/-- info: 'Navier.Endpoint.GuardedEpisode.Policy.identity_initialClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.Policy.identity_initialClosure

/-- info: 'Navier.Endpoint.GuardedEpisode.IntervalEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.IntervalEvidence

/-- info: 'Navier.Endpoint.GuardedEpisode.IntervalEvidence.duration_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.IntervalEvidence.duration_positive

/-- info: 'Navier.Endpoint.GuardedEpisode.IntervalEvidence.fields_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.IntervalEvidence.fields_below

/-- info: 'Navier.Endpoint.GuardedEpisode.IntervalEvidence.absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.IntervalEvidence.absent

/-- info: 'Navier.Endpoint.GuardedEpisode.IntervalEvidence.initialClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.IntervalEvidence.initialClosure

/-- info: 'Navier.Endpoint.GuardedEpisode.field_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.field_extension

/-- info: 'Navier.Endpoint.GuardedEpisode.DelayAccuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.DelayAccuracy

/-- info: 'Navier.Endpoint.GuardedEpisode.DelayAccuracy.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.DelayAccuracy.preserves

/-- info: 'Navier.Endpoint.GuardedEpisode.SourceFamily.afterDelay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.SourceFamily.afterDelay

/-- info: 'Navier.Endpoint.GuardedEpisode.IntervalEvidence.delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.IntervalEvidence.delay

/-- info: 'Navier.Endpoint.GuardedEpisode.SourceFamily.afterReset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.SourceFamily.afterReset

/-- info: 'Navier.Endpoint.GuardedEpisode.reset_retains_inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisode.reset_retains_inherited
