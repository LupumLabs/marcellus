import Navier.FreeSurfaceGeometrySource.Midpoint
import Navier.FreeSurfaceGeometrySource.Limits
import Navier.FreeSurfaceGeometrySource.Stack

/-! The few unguarded native operations in a node transition are safe under
the actual admitted search invariant. Checked arithmetic remains free to
refuse, including when these interval-control facts hold. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdvanceArithmetic

open free_surface.geometry Arithmetic State

theorem inspected_total {limits : free_surface.geometry.Limits} {inspected : U16}
    (limitsSound : Limits.Sound limits) (before : ¬inspected >= limits.nodes) :
    ∃ returned, (inspected+1#u16 : Result U16) = ok returned := by
  have nodes := limitsSound.nodes
  obtain ⟨returned, called, _⟩ := spec_imp_exists
    (U16.add_spec (x := inspected) (y := 1#u16) (by scalar_tac))
  exact ⟨returned, called⟩

theorem radius_total {query : Query} {state : search.Search} {middle : I128}
    (invariant : Invariant query state)
    (middleCall : fixed.Enclosure.midpoint state.current.interval = ok (.Ok middle)) :
    ∃ left right,
      (middle-state.current.interval.lower : Result I128) = ok left ∧
      (state.current.interval.upper-middle : Result I128) = ok right := by
  have bounds := invariant.current_bounds
  have between := Midpoint.midpoint_between bounds.2.1 middleCall
  have lowerNonnegative := bounds.1
  have middleNonnegative : 0 ≤ middle.val := lowerNonnegative.trans between.1
  have middleMaximum := middle.hmax
  have upperMaximum := state.current.interval.upper.hmax
  obtain ⟨left, leftCall, _⟩ := spec_imp_exists
    (I128.sub_spec (x := middle) (y := state.current.interval.lower)
      (by scalar_tac) (by scalar_tac))
  obtain ⟨right, rightCall, _⟩ := spec_imp_exists
    (I128.sub_spec (x := state.current.interval.upper) (y := middle)
      (by scalar_tac) (by scalar_tac))
  exact ⟨left, right, leftCall, rightCall⟩

theorem pop_total (state : search.Search) (bounded : state.pending.val ≤ 25)
    (nonempty : ¬state.pending = 0#usize) :
    ∃ pending node, (state.pending-1#usize : Result Usize) = ok pending ∧
      Array.index_usize state.stack pending = ok node := by
  obtain ⟨pending, pendingCall, pendingValue⟩ := spec_imp_exists
    (Usize.sub_spec (x := state.pending) (y := 1#usize) (by scalar_tac))
  have inside : pending.val < 25 := by scalar_tac
  exact ⟨pending, _, pendingCall, Stack.read state.stack pending inside⟩

#print axioms inspected_total
#print axioms radius_total
#print axioms pop_total

end Navier.FreeSurfaceGeometrySource.AdvanceArithmetic
