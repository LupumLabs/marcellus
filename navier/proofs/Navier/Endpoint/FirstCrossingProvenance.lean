import Navier.Endpoint.GuardedEpisode
import Navier.Endpoint.FirstReach

/-! A strict guard prefix is carried on the exact family at the cut where the
guard was armed. The current numerical source may change with every delay.

At the extracted boundary, the native history must identify the armed origin,
fixed operator, velocity and policy. It must supply the exact elapsed coordinate
of each live and staged clock relative to that origin, the interpretation and
inclusion proofs for source descriptors, and evidence for the actual staged
field and position. The native owner also binds the stock and reset preflight to
that preparation and controls its installation. -/

namespace Navier.Endpoint.FirstCrossingProvenance

set_option autoImplicit false

open Set GuardedEpisode
open scoped NNReal

noncomputable section

variable {ring : Ring} {domain : Spatial.Domain}

theorem cut_delay_zero (reference : Hybrid.Cut ring domain) (velocity : ℝ) :
    reference.delay velocity 0 = reference := by
  cases reference <;> simp [Hybrid.Cut.delay, ring.endpoint_zero, Hybrid.advect]

theorem cut_delay_add (reference : Hybrid.Cut ring domain) (velocity : ℝ)
    (first second : ℝ≥0) :
    reference.delay velocity (first + second) =
      (reference.delay velocity first).delay velocity second := by
  cases reference <;>
    simp [Hybrid.Cut.delay, NNReal.coe_add, ring.endpoint_add, Hybrid.advect,
      mul_add, add_assoc]

/-- The exact image of the retained origin is covered by the current family.
An enclosing current family may supply local evidence. Firstness remains scoped
to the retained origin members throughout the episode. -/
structure History (policy : GuardedEpisode.Policy ring) (origin : Set (Hybrid.Cut ring domain))
    (velocity : ℝ) (elapsed : ℝ≥0) {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    (family : SourceFamily source grade) : Prop where
  nonempty : origin.Nonempty
  excluded : policy.Absent origin velocity elapsed
  sourceMap : MapsTo (fun reference => reference.delay velocity elapsed) origin family.members

variable {policy : GuardedEpisode.Policy ring} {origin : Set (Hybrid.Cut ring domain)}
variable {source candidate : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
variable {velocity : ℝ} {elapsed duration localField localMotion : ℝ≥0}
variable {family : SourceFamily source grade}

theorem History.start (clear : policy.InitiallyClear family.members) :
    History policy family.members velocity 0 family where
  nonempty := family.nonempty
  excluded := (policy.absent_zero_iff family.members velocity).mpr clear
  sourceMap := by
    intro reference member
    simpa only [cut_delay_zero] using member

theorem History.restrict (history : History policy origin velocity elapsed family)
    {retained : Set (Hybrid.Cut ring domain)} (included : retained ⊆ origin)
    (nonempty : retained.Nonempty) : History policy retained velocity elapsed family where
  nonempty := nonempty
  excluded := fun reference member => history.excluded reference (included member)
  sourceMap := by
    intro reference member
    exact history.sourceMap (included member)

private theorem append_prefix {localMembers : Set (Hybrid.Cut ring domain)}
    (history : policy.Absent origin velocity elapsed)
    (sourceMap : MapsTo (fun reference => reference.delay velocity elapsed) origin localMembers)
    (localPrefix : policy.Absent localMembers velocity duration) :
    policy.Absent origin velocity (elapsed + duration) := by
  intro reference member time inRange
  by_cases inHistory : time ≤ elapsed
  · exact history reference member time inHistory
  · have within : time - elapsed ≤ duration := tsub_le_iff_left.mpr inRange
    have shifted := localPrefix (reference.delay velocity elapsed) (sourceMap member)
      (time - elapsed) within
    rwa [← cut_delay_add, add_tsub_cancel_of_le (le_of_not_ge inHistory)] at shifted

/-- Extend a clear history with the audited delay. The installed candidate is the
next numerical source and the reference image retains the exact elapsed shift. -/
theorem History.advance (history : History policy origin velocity elapsed family)
    (clear : policy.Absent family.members velocity duration)
    (accuracy : DelayAccuracy source candidate velocity duration localField localMotion) :
    History policy origin velocity (elapsed + duration)
      (family.afterDelay velocity duration localField localMotion accuracy) where
  nonempty := history.nonempty
  excluded := append_prefix history.excluded history.sourceMap clear
  sourceMap := by
    intro reference member
    exact ⟨reference.delay velocity elapsed, history.sourceMap member,
      (cut_delay_add reference velocity elapsed duration).symm⟩

/-- Pull the local guard and endpoint audit back to the same exact reference,
at the same upper cut. The guard verifier may use a different enclosing family
provided it covers the exact image of the retained origin. -/
theorem History.join (history : History policy origin velocity elapsed family)
    {guardMembers : Set (Hybrid.Cut ring domain)} {lower upper : ℝ≥0}
    (guardSource : MapsTo (fun reference => reference.delay velocity elapsed) origin guardMembers)
    (localPrefix : policy.Absent guardMembers velocity lower)
    (localUpper : ∀ reference ∈ guardMembers, policy.Active (reference.delay velocity upper))
    (accuracy : DelayAccuracy source candidate velocity upper localField localMotion) :
    policy.Absent origin velocity (elapsed + lower) ∧
      ∀ reference ∈ origin,
        policy.Active (reference.delay velocity (elapsed + upper)) ∧
        Hybrid.Related candidate (reference.delay velocity (elapsed + upper))
          (grade.delay domain localField localMotion) := by
  refine ⟨append_prefix history.excluded guardSource localPrefix, ?_⟩
  intro reference member
  rw [cut_delay_add]
  exact ⟨localUpper _ (guardSource member),
    accuracy.preserves (family.related _ (history.sourceMap member))⟩

def cellPolicy (cell : Fin ring.cells) (threshold : ℝ) : GuardedEpisode.Policy ring :=
  ⟨[⟨cell, threshold⟩], by simp⟩

/-- Given eligibility of the translated firing cut, relate the staged candidate there
and bound each retained origin member's first reach in the translated window. -/
theorem History.firstReach {cell : Fin ring.cells} {threshold : ℝ} {eligible : ℝ → Prop}
    (history : History (cellPolicy cell threshold) origin velocity elapsed family)
    {guardMembers : Set (Hybrid.Cut ring domain)} {lower upper : ℝ≥0}
    (guardSource : MapsTo (fun reference => reference.delay velocity elapsed) origin guardMembers)
    (localPrefix : (cellPolicy cell threshold).Absent guardMembers velocity lower)
    (localUpper : ∀ reference ∈ guardMembers,
      (cellPolicy cell threshold).Active (reference.delay velocity upper))
    (accuracy : DelayAccuracy source candidate velocity upper localField localMotion)
    (eligibleUpper : eligible (elapsed + upper : ℝ≥0)) :
    ∀ reference ∈ origin,
      Hybrid.Related candidate (reference.delay velocity (elapsed + upper))
        (grade.delay domain localField localMotion) ∧
      ∃ time ∈ Ioc ((elapsed + lower : ℝ≥0) : ℝ) ((elapsed + upper : ℝ≥0) : ℝ),
        FirstReach.IsFirstReach (FirstReach.cellGuard ring cell threshold (field reference)) 0 time ∧
        ring.endpoint time (field reference) cell = threshold := by
  obtain ⟨excluded, endpoint⟩ := history.join guardSource localPrefix localUpper accuracy
  let guard := fun reference : Hybrid.Cut ring domain =>
    FirstReach.cellGuard ring cell threshold (field reference)
  have sign (reference : Hybrid.Cut ring domain) (time : ℝ≥0) :
      (cellPolicy cell threshold).Active (reference.delay velocity time) ↔ 0 ≤ guard reference time := by
    simp [GuardedEpisode.Policy.Active, cellPolicy, field_delay, guard, FirstReach.cellGuard, sub_nonneg]
  have below : FirstReach.StrictlyBelowOn guard origin 0 (elapsed + lower : ℝ≥0) := by
    intro reference member time within
    let offset : ℝ≥0 := ⟨time, within.1⟩
    have throughLower : offset ≤ elapsed + lower := within.2
    exact lt_of_not_ge ((sign reference offset).not.mp (excluded reference member offset throughLower))
  have commonCut : FirstReach.CommonCut eligible guard origin (elapsed + upper : ℝ≥0) :=
    ⟨eligibleUpper, fun reference member => (sign reference _).mp (endpoint reference member).1⟩
  have ordered : elapsed + lower < elapsed + upper := by
    obtain ⟨reference, member⟩ := history.nonempty
    exact lt_of_not_ge fun reversed =>
      excluded reference member (elapsed + upper) reversed (endpoint reference member).1
  intro reference member
  obtain ⟨time, inside, first, zero⟩ := FirstReach.firstReach_at_common_cut
    (elapsed + lower).property (show ((elapsed + lower : ℝ≥0) : ℝ) < (elapsed + upper : ℝ≥0) from ordered)
    (fun reference _ => (FirstReach.cellGuard_continuous ring cell threshold (field reference)).continuousOn)
    below commonCut reference member
  exact ⟨(endpoint reference member).2, time, inside, first, sub_eq_zero.mp zero⟩

end
end Navier.Endpoint.FirstCrossingProvenance

/-! Exact axiom reports for the public declarations. -/

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.cut_delay_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.cut_delay_zero

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.cut_delay_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.cut_delay_add

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.History

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.History.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.History.start

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.History.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.History.restrict

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.History.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.History.advance

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.History.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.History.join

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.cellPolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.cellPolicy

/-- info: 'Navier.Endpoint.FirstCrossingProvenance.History.firstReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenance.History.firstReach
