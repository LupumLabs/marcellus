import Navier.FreeSurfaceGeometrySource.Limits
import Navier.FreeSurfaceGeometrySource.TotalFlow

/-! Every actual refinement call with admitted limits returns a typed result.
Native depth/pending increments and array writes are justified by their emitted
guards. A malformed or exhausted stack yields capacity, not a panic. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.RefineTotal

open free_surface.geometry Arithmetic TotalFlow

private theorem stack_length (state : search.Search) : Slice.len (Array.to_slice state.stack) = 25#usize := by
  have value : (Slice.len (Array.to_slice state.stack)).val = 25 := by simp [Array.to_slice]
  scalar_tac

theorem refine_total (query : Query) (limits : free_surface.geometry.Limits)
    (current : search.Node) (parameters : I128 × I128) (point : kernel.Point)
    (derivative : Interval) (state : search.Search) (limitsSound : Limits.Sound limits) :
    ∃ returned, search.refine query limits current parameters point derivative state = ok returned := by
  rcases parameters with ⟨middle, width⟩
  simp only [search.refine, lift, bind_tc_ok, stack_length, search.unresolved]
  change ∃ returned, (if current.depth >= limits.depth then _ else _) = ok returned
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
    | exact ⟨_, rfl⟩
    | (with_reducible apply bind_total (updateTotal (by scalar_tac) _)
       intro updated)
    | (with_reducible apply bind_total (pendingTotal (by scalar_tac))
       intro pending)
    | split

#print axioms refine_total

end Navier.FreeSurfaceGeometrySource.RefineTotal
