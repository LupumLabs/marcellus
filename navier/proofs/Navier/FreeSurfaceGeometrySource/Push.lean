import Navier.FreeSurfaceGeometrySource.Stack

/-! The actual left-first stack split preserves every possible root. The
right sibling's inherited existence witness is allowed to remain in the left
subtree until prefix exclusion justifies moving it into that right sibling. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Push

open free_surface.geometry Arithmetic SearchMeaning State

theorem saved_after_establishment {query : Query} {prior : search.Search} {established : Bool}
    (invariant : Invariant query prior)
    (existence : established = true → Exists query prior.current.interval) :
    Saved query (if established then some prior.current.interval else prior.existence) := by
  by_cases bit : established = true
  · simp only [bit, if_true, Saved]
    exact ⟨invariant.current_bounds, existence bit⟩
  · simp only [bit]
    exact invariant.certificate.saved

theorem prepared {query : Query} {prior : search.Search} {established : Bool} {inspected : U16}
    (invariant : Invariant query prior)
    (existence : established = true → Exists query prior.current.interval)
    (inspectedBound : inspected.val ≤ 128) :
    Invariant query { prior with
      existence := if established then some prior.current.interval else prior.existence
      inspected } := by
  constructor
  · constructor
    · exact invariant.certificate.prefix_nonnegative
    · exact invariant.certificate.prefix_within
    · exact invariant.certificate.prefix_free
    · exact saved_after_establishment invariant existence
  · exact invariant.current_bounds
  · exact invariant.current_depth
  · exact invariant.current_prefix
  · exact invariant.current_existence
  · exact invariant.pending_bound
  · exact invariant.pending_bounds
  · exact invariant.pending_depth
  · exact invariant.pending_existence
  · exact invariant.roots_covered
  · exact inspectedBound

theorem split {query : Query} {prior : search.Search} {middle : I128} {depth : U8}
    {established : Bool} {stack : Array search.Node 25#usize} {pending : Usize} {inspected : U16}
    (invariant : Invariant query prior)
    (between : prior.current.interval.lower.val ≤ middle.val ∧ middle.val ≤ prior.current.interval.upper.val)
    (existence : established = true → Exists query prior.current.interval)
    (room : prior.pending.val < 25)
    (updateCall : Array.update prior.stack prior.pending {
      interval := { lower := middle, upper := prior.current.interval.upper }
      depth
      existence := established } = ok stack)
    (pendingValue : pending.val = prior.pending.val+1) (depthBound : depth.val ≤ 24)
    (inspectedBound : inspected.val ≤ 128) :
    Invariant query {
      current := { interval := { lower := prior.current.interval.lower, upper := middle }, depth, existence := false }
      «prefix» := prior.«prefix»
      existence := if established then some prior.current.interval else prior.existence
      stack
      pending
      inspected } := by
  let top : Fin 25 := ⟨prior.pending.val, room⟩
  let right : search.Node := {
    interval := { lower := middle, upper := prior.current.interval.upper }
    depth
    existence := established }
  have topEntry : Stack.entry stack top = right := by
    simpa [top, right] using Stack.update_entry room updateCall top
  have oldEntry : ∀ index : Fin 25, index.val < prior.pending.val →
      Stack.entry stack index = stackAt prior index := by
    intro index live
    have different : index.val ≠ prior.pending.val := Nat.ne_of_lt live
    simpa only [if_neg different, Stack.entry, stackAt] using Stack.update_entry room updateCall index
  have rightBounds : SpanBounds query right.interval := by
    change 0 ≤ middle.val ∧ middle.val ≤ prior.current.interval.upper.val ∧
      prior.current.interval.upper.val ≤ query.ray.cutoff.val
    exact ⟨invariant.current_bounds.1.trans between.1, between.2, invariant.current_bounds.2.2⟩
  constructor
  · constructor
    · exact invariant.certificate.prefix_nonnegative
    · exact invariant.certificate.prefix_within
    · exact invariant.certificate.prefix_free
    · exact saved_after_establishment invariant existence
  · change 0 ≤ prior.current.interval.lower.val ∧ prior.current.interval.lower.val ≤ middle.val ∧
      middle.val ≤ query.ray.cutoff.val
    exact ⟨invariant.current_bounds.1, between.1, between.2.trans invariant.current_bounds.2.2⟩
  · exact depthBound
  · exact invariant.current_prefix
  · intro impossible
    simp at impossible
  · dsimp only
    omega
  · intro index live
    change SpanBounds query (Stack.entry stack index).interval
    by_cases atTop : index.val = prior.pending.val
    · have sameIndex : index = top := Fin.ext atTop
      rw [sameIndex, topEntry]
      exact rightBounds
    · have oldLive : index.val < prior.pending.val := by dsimp only at live; omega
      rw [oldEntry index oldLive]
      exact invariant.pending_bounds index oldLive
  · intro index live
    change (Stack.entry stack index).depth.val ≤ 24
    by_cases atTop : index.val = prior.pending.val
    · have sameIndex : index = top := Fin.ext atTop
      rw [sameIndex, topEntry]
      exact depthBound
    · have oldLive : index.val < prior.pending.val := by dsimp only at live; omega
      rw [oldEntry index oldLive]
      exact invariant.pending_depth index oldLive
  · intro index live bit
    change ∃ parameter, Domain query parameter ∧ Root query parameter ∧
      parameter ≤ real (Stack.entry stack index).interval.upper
    by_cases atTop : index.val = prior.pending.val
    · have sameIndex : index = top := Fin.ext atTop
      have establishedBit : established = true := by
        change (Stack.entry stack index).existence = true at bit
        rw [sameIndex, topEntry] at bit
        exact bit
      obtain ⟨parameter, within, root⟩ := existence establishedBit
      refine ⟨parameter, interval_in_domain invariant.current_bounds within, root, ?_⟩
      rw [sameIndex, topEntry]
      exact within.2
    · have oldLive : index.val < prior.pending.val := by dsimp only at live; omega
      change (Stack.entry stack index).existence = true at bit
      rw [oldEntry index oldLive] at bit ⊢
      exact invariant.pending_existence index oldLive bit
  · intro parameter domain root
    rcases invariant.roots_covered parameter domain root with within | ⟨index, live, within⟩
    · by_cases onLeft : parameter ≤ real middle
      · exact Or.inl ⟨within.1, onLeft⟩
      · apply Or.inr
        refine ⟨top, ?_, ?_⟩
        · dsimp only [top]
          omega
        · change In (Stack.entry stack top).interval parameter
          rw [topEntry]
          exact ⟨le_of_not_ge onLeft, within.2⟩
    · apply Or.inr
      refine ⟨index, ?_, ?_⟩
      · dsimp only
        omega
      · change In (Stack.entry stack index).interval parameter
        rw [oldEntry index live]
        exact within
  · exact inspectedBound

#print axioms saved_after_establishment
#print axioms prepared
#print axioms split

end Navier.FreeSurfaceGeometrySource.Push
