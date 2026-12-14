import Navier.ReleasePreparation
import Minerva.Verification.PetriPreparation
import Petri.Firing

/-! Aligned Minerva rows suffice for ordinary selection, including refusal. -/

namespace Navier.ReleasePreparation

open Aeneas Aeneas.Std Result
open minerva.metis.petri execution
open Minerva.Verification.PetriPreparation

/-- Private Rust gates retain these widths through scratch writes and buffer swaps. -/
structure Aligned {X : Type} (source : PetriExecution X) : Prop where
  scratch : source.state.candidate.val.length = source.state.marking.val.length
  rows : ∀ i (inside : i < source.net.transitions.val.length),
    source.net.transitions.val[i].pre.val.length = source.state.marking.val.length ∧
    source.net.transitions.val[i].post.val.length = source.state.marking.val.length

theorem Aligned.with_state {X : Type} {source : PetriExecution X} (aligned : Aligned source)
    (next : ExecutionState X)
    (marking : next.marking.val.length = source.state.marking.val.length)
    (scratch : next.candidate.val.length = source.state.marking.val.length) :
    Aligned { source with state := next } := by
  refine ⟨scratch.trans marking.symm, ?_⟩
  intro i inside
  exact ⟨(aligned.rows i inside).1.trans marking.symm, (aligned.rows i inside).2.trans marking.symm⟩

private theorem firing_width (marking pre post scratch : Slice U64) (remaining : U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length) :
    ∃ decision next, firing.prepare marking pre post remaining scratch = ok (decision, next) ∧
      next.val.length = marking.val.length := by
  obtain ⟨⟨decision, next⟩, actual, disabled, exhausted, prepared⟩ :=
    Petri.prepare_spec marking pre post scratch remaining preWidth postWidth scratchWidth
  refine ⟨decision, next, actual, ?_⟩
  by_cases available : Petri.Available marking pre
  · by_cases empty : remaining = 0#u64
    · exact (congrArg (fun pair => pair.2.val.length) (exhausted available empty)).trans scratchWidth
    · have written := prepared available empty
      cases decision with
      | Ok value => cases value; exact written.width
      | Err error =>
        cases error <;> simp only [Petri.FiringResult] at written
        exact written.2.2.width
  · exact (congrArg (fun pair => pair.2.val.length) (disabled available)).trans scratchWidth

theorem prepare_spec {X : Type} (source : PetriExecution X) (action : Usize)
    (aligned : Aligned source) :
    ∃ decision back, PetriExecution.prepare source action = ok (decision, back) ∧
      Aligned (back decision) ∧
      match decision with
      | .Err _ => True
      | .Ok firing => firing.state.marking = source.state.marking ∧
          firing.state.candidate.val.length = source.state.marking.val.length := by
  by_cases inside : action.val < source.net.transitions.val.length
  · have selected := transition_inside source.net action inside
    obtain ⟨preWidth, postWidth⟩ := aligned.rows action.val inside
    obtain ⟨decision, scratch, prepared, width⟩ := firing_width
      (alloc.vec.Vec.deref source.state.marking) source.net.transitions.val[action.val].pre
      source.net.transitions.val[action.val].post (alloc.vec.Vec.deref source.state.candidate)
      source.state.remaining preWidth postWidth aligned.scratch
    cases decision with
    | Err error =>
      exact ⟨_, _, prepare_refused source action _ scratch error selected prepared,
        aligned.with_state _ rfl width, trivial⟩
    | Ok value =>
      cases value
      exact ⟨_, _, prepare_ready source action _ scratch selected prepared,
        aligned.with_state _ rfl width, rfl, width⟩
  · exact ⟨_, _, prepare_outside source action (by omega), aligned, trivial⟩

theorem prepare_total {X : Type} (source : PetriExecution X) (action : Usize)
    (aligned : Aligned source) :
    ∃ decision back, PetriExecution.prepare source action = ok (decision, back) := by
  obtain ⟨decision, back, actual, _⟩ := prepare_spec source action aligned
  exact ⟨decision, back, actual⟩

theorem prepare_preserves {X : Type} (source : PetriExecution X) (action : Usize)
    (aligned : Aligned source) (decision : core.result.Result (PetriFiring X) PetriSelectionError)
    (back : core.result.Result (PetriFiring X) PetriSelectionError → PetriExecution X)
    (actual : PetriExecution.prepare source action = ok (decision, back)) :
    Aligned (back decision) ∧
      match decision with
      | .Err _ => True
      | .Ok firing => firing.state.marking = source.state.marking ∧
          firing.state.candidate.val.length = source.state.marking.val.length := by
  obtain ⟨result, restore, returned, preserved⟩ := prepare_spec source action aligned
  rw [actual] at returned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj returned)
  cases decision <;> exact preserved

end Navier.ReleasePreparation

/-- info: 'Navier.ReleasePreparation.Aligned.with_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleasePreparation.Aligned.with_state

/-- info: 'Navier.ReleasePreparation.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleasePreparation.prepare_spec

/-- info: 'Navier.ReleasePreparation.prepare_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleasePreparation.prepare_preserves

/-- info: 'Navier.ReleasePreparation.prepare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleasePreparation.prepare_total
