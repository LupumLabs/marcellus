import Navier.FreeSurfaceGeometrySource.RefineTotal

/-! Refinement never changes the node-inspection counter, on any returned
branch, including refusal. This is checked on the actual emitted function. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.RefineControl

open free_surface.geometry Arithmetic

theorem bind_post {α β : Type} {operation : Result α} {next : α → Result β} {post : β → Prop}
    (operationTotal : ∃ value, operation = ok value)
    (nextPost : ∀ value, ∃ returned, next value = ok returned ∧ post returned) :
    ∃ returned, (do let value ← operation; next value) = ok returned ∧ post returned := by
  obtain ⟨value, operationCall⟩ := operationTotal
  obtain ⟨returned, nextCall, property⟩ := nextPost value
  exact ⟨returned, by rw [operationCall, bind_tc_ok, nextCall], property⟩

private theorem stack_length (state : search.Search) : Slice.len (Array.to_slice state.stack) = 25#usize := by
  have value : (Slice.len (Array.to_slice state.stack)).val = 25 := by simp [Array.to_slice]
  scalar_tac

theorem refine_post (query : Query) (limits : free_surface.geometry.Limits)
    (current : search.Node) (parameters : I128 × I128) (point : kernel.Point)
    (derivative : Interval) (state : search.Search) (limitsSound : Limits.Sound limits) :
    ∃ returned, search.refine query limits current parameters point derivative state = ok returned ∧
      returned.2.inspected = state.inspected := by
  rcases parameters with ⟨middle, width⟩
  simp only [search.refine, lift, bind_tc_ok, stack_length, search.unresolved]
  change ∃ returned, (if current.depth >= limits.depth then _ else _) = ok returned ∧ _
  by_cases atDepth : current.depth >= limits.depth
  · rw [if_pos atDepth]
    cases current.existence <;>
      by_cases narrow : width <= query.requirements.«parameter» <;> simp [narrow]
  · rw [if_neg atDepth]
    have depthBound := limitsSound.depth
    obtain ⟨depth, depthCall, _⟩ := spec_imp_exists
      (U8.add_spec (x := current.depth) (y := 1#u8) (by scalar_tac))
    simp only [depthCall, bind_tc_ok]
    have pendingTotal : state.pending.val < 25 →
        ∃ pending, (state.pending+1#usize : Result Usize) = ok pending := by
      intro inside
      obtain ⟨pending, called, _⟩ := spec_imp_exists
        (Usize.add_spec (x := state.pending) (y := 1#usize) (by scalar_tac))
      exact ⟨pending, called⟩
    have updateTotal : state.pending.val < 25 → ∀ node : search.Node,
        ∃ updated, Array.update state.stack state.pending node = ok updated := by
      intro inside node
      obtain ⟨updated, called, _⟩ := spec_imp_exists
        (Array.update_spec state.stack state.pending node (by simpa using inside))
      exact ⟨updated, called⟩
    repeat' first
    | exact ⟨_, rfl, rfl⟩
    | (with_reducible apply bind_post (updateTotal (by scalar_tac) _)
       intro updated)
    | (with_reducible apply bind_post (pendingTotal (by scalar_tac))
       intro pending)
    | split

theorem inspected_unchanged {query : Query} {limits : free_surface.geometry.Limits}
    {current : search.Node} {parameters : I128 × I128} {point : kernel.Point}
    {derivative : Interval} {state next : search.Search}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (limitsSound : Limits.Sound limits)
    (called : search.refine query limits current parameters point derivative state = ok (returned, next)) :
    next.inspected = state.inspected := by
  obtain ⟨pair, exactCall, property⟩ := refine_post query limits current parameters point derivative state limitsSound
  rw [called] at exactCall
  cases exactCall
  exact property

#print axioms refine_post
#print axioms inspected_unchanged

end Navier.FreeSurfaceGeometrySource.RefineControl
