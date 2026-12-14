import Mathlib.Order.Closure

/-!
Observational saturation on complete-state sets. Compatibility with future
transitions is an independent obligation; computations retain actual support.
-/

namespace Navier.Semantics

variable {State Test Observation : Type*}

def agreesOn (observe : Test → State → Observation) (tests : Set Test)
    (x y : State) : Prop := ∀ test ∈ tests, observe test x = observe test y

/-- Saturation by the observations available at this boundary. -/
def observationClosure (observe : Test → State → Observation) (tests : Set Test) :
    ClosureOperator (Set State) where
  toFun states := {y | ∃ x ∈ states, agreesOn observe tests x y}
  monotone' := by
    intro states larger included y witness
    obtain ⟨x, hx, same⟩ := witness
    exact ⟨x, included hx, same⟩
  le_closure' := by
    intro states x hx
    exact ⟨x, hx, fun _ _ => rfl⟩
  idempotent' := by
    intro states
    apply Set.ext
    intro z
    constructor
    · rintro ⟨y, ⟨x, hx, xy⟩, yz⟩
      exact ⟨x, hx, fun test ht => (xy test ht).trans (yz test ht)⟩
    · intro hz
      exact ⟨z, hz, fun _ _ => rfl⟩

theorem more_tests_smaller_closure (observe : Test → State → Observation)
    {small large : Set Test} (included : small ⊆ large) (states : Set State) :
    observationClosure observe large states ⊆ observationClosure observe small states := by
  rintro y ⟨x, hx, same⟩
  exact ⟨x, hx, fun test ht => same test (included ht)⟩

theorem finer_tests_cannot_recover_erased_information (observe : Test → State → Observation)
    {small large : Set Test} (included : small ⊆ large) (states : Set State) :
    observationClosure observe large (observationClosure observe small states) =
      observationClosure observe small states := by
  apply le_antisymm
  · exact (more_tests_smaller_closure observe included _).trans_eq
      ((observationClosure observe small).idempotent states)
  · exact (observationClosure observe large).le_closure _

variable {Target TargetTest TargetObservation : Type*}

theorem observation_image_iff (observe : Test → State → Observation) (tests : Set Test)
    (observeTarget : TargetTest → Target → TargetObservation) (targetTests : Set TargetTest)
    (transition : State → Target) :
    (∀ states, transition '' observationClosure observe tests states ⊆
      observationClosure observeTarget targetTests (transition '' states)) ↔
    (∀ x y, agreesOn observe tests x y →
      agreesOn observeTarget targetTests (transition x) (transition y)) := by
  constructor
  · intro compatible x y same
    have member : transition y ∈ transition '' observationClosure observe tests {x} :=
      ⟨y, ⟨x, Set.mem_singleton x, same⟩, rfl⟩
    obtain ⟨_, ⟨source, sourceMember, rfl⟩, related⟩ := compatible {x} member
    have sourceEq : source = x := sourceMember
    simpa only [sourceEq] using related
  · intro compatible states output member
    obtain ⟨y, ⟨x, member, same⟩, rfl⟩ := member
    exact ⟨transition x, Set.mem_image_of_mem transition member, compatible x y same⟩

theorem observation_saturated_image_iff (observe : Test → State → Observation) (tests : Set Test)
    (observeTarget : TargetTest → Target → TargetObservation) (targetTests : Set TargetTest)
    (transition : State → Target) :
    (∀ states, observationClosure observeTarget targetTests
      (transition '' observationClosure observe tests states) =
      observationClosure observeTarget targetTests (transition '' states)) ↔
    (∀ x y, agreesOn observe tests x y →
      agreesOn observeTarget targetTests (transition x) (transition y)) := by
  rw [← observation_image_iff observe tests observeTarget targetTests transition]
  constructor
  · intro equality states
    exact (observationClosure observeTarget targetTests).le_closure _ |>.trans_eq (equality states)
  · intro compatible states
    apply le_antisymm
    · exact ((observationClosure observeTarget targetTests).monotone (compatible states)).trans_eq
        ((observationClosure observeTarget targetTests).idempotent _)
    · exact (observationClosure observeTarget targetTests).monotone
        (Set.image_mono ((observationClosure observe tests).le_closure states))

theorem observation_support_iff (observe : Test → State → Observation) (tests : Set Test)
    (observeTarget : TargetTest → Target → TargetObservation) (targetTests : Set TargetTest)
    (transition : State → Set Target) :
    (∀ states, {z | ∃ y ∈ observationClosure observe tests states, z ∈ transition y} ⊆
      observationClosure observeTarget targetTests {z | ∃ x ∈ states, z ∈ transition x}) ↔
    (∀ x y, agreesOn observe tests x y → ∀ z ∈ transition y,
      ∃ z' ∈ transition x, agreesOn observeTarget targetTests z' z) := by
  constructor
  · intro compatible x y same z member
    obtain ⟨z', ⟨source, sourceMember, occurs⟩, related⟩ :=
      compatible {x} ⟨y, ⟨x, Set.mem_singleton x, same⟩, member⟩
    have sourceEq : source = x := sourceMember
    exact ⟨z', sourceEq ▸ occurs, related⟩
  · intro compatible states z member
    obtain ⟨y, ⟨x, sourceMember, same⟩, occurs⟩ := member
    obtain ⟨z', previous, related⟩ := compatible x y same z occurs
    exact ⟨z', ⟨x, sourceMember, previous⟩, related⟩


/- The hidden Boolean is a suspended packet location exposed by release. -/
namespace PacketBoundary

def readout (afterRelease hiddenLocation : Bool) : Bool :=
  if afterRelease then hiddenLocation else false

theorem current_test_identifies_locations :
    agreesOn readout ({false} : Set Bool) false true := by
  intro test ht
  have : test = false := ht
  subst test
  rfl

theorem release_test_distinguishes_locations :
    ¬ agreesOn readout (Set.univ : Set Bool) false true := by
  intro same
  have impossible := same true (Set.mem_univ true)
  exact Bool.false_ne_true impossible

theorem no_release_readout_from_current_readout :
    ¬ ∃ upgrade : Bool → Bool, ∀ location, readout true location = upgrade (readout false location) := by
  rintro ⟨upgrade, agrees⟩
  exact Bool.false_ne_true ((agrees false).trans (agrees true).symm)

end PacketBoundary
end Navier.Semantics

/-- info: 'Navier.Semantics.observationClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.observationClosure
/-- info: 'Navier.Semantics.more_tests_smaller_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.more_tests_smaller_closure
/-- info: 'Navier.Semantics.PacketBoundary.current_test_identifies_locations' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.PacketBoundary.current_test_identifies_locations
/-- info: 'Navier.Semantics.PacketBoundary.release_test_distinguishes_locations' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.PacketBoundary.release_test_distinguishes_locations

/-- info: 'Navier.Semantics.finer_tests_cannot_recover_erased_information' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.finer_tests_cannot_recover_erased_information
/-- info: 'Navier.Semantics.PacketBoundary.no_release_readout_from_current_readout' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.PacketBoundary.no_release_readout_from_current_readout

/-- info: 'Navier.Semantics.observation_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.observation_image_iff

/-- info: 'Navier.Semantics.observation_saturated_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.observation_saturated_image_iff

/-- info: 'Navier.Semantics.observation_support_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.observation_support_iff
