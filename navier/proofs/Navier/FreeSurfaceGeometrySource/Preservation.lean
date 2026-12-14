import Navier.FreeSurfaceGeometrySource.Stack

/-! Authority-preserving record updates used by the actual node transition.
Each call supplies actual stack read/update equations and concrete bounds. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Preservation

open free_surface.geometry Arithmetic SearchMeaning State

theorem miss_after_exclusion {query : Query} {prior : search.Search}
    (invariant : Invariant query prior) (excluded : Excluded query prior.current.interval)
    (nonePending : prior.pending.val = 0) : Miss query := by
  intro parameter domain root
  rcases invariant.roots_covered parameter domain root with within | ⟨index, impossible, _⟩
  · exact excluded parameter within root
  · omega

theorem pop_after_exclusion {query : Query} {prior : search.Search}
    {position : Usize} {node : search.Node} {inspected : U16}
    (invariant : Invariant query prior) (excluded : Excluded query prior.current.interval)
    (hasPending : 0 < prior.pending.val) (positionValue : position.val = prior.pending.val-1)
    (nodeCall : Array.index_usize prior.stack position = ok node)
    (matching : node.interval.lower = prior.current.interval.upper)
    (inspectedBound : inspected.val ≤ 128) :
    Invariant query { prior with
      current := node
      «prefix» := prior.current.interval.upper
      pending := position
      inspected } := by
  have positionBound : position.val < 25 := by have bound := invariant.pending_bound; omega
  let top : Fin 25 := ⟨position.val, positionBound⟩
  have topLive : top.val < prior.pending.val := by dsimp only [top]; omega
  have nodeSame : node = stackAt prior top := Stack.read_value positionBound nodeCall
  have bounds : SpanBounds query node.interval := by
    rw [nodeSame]
    exact invariant.pending_bounds top topLive
  have earlier : PrefixFree query prior.current.interval.lower := by
    rw [invariant.current_prefix]
    exact invariant.certificate.prefix_free
  have free := Signs.prefix_extend earlier excluded
  have certificate : Certificate query { prior with
      current := node
      «prefix» := prior.current.interval.upper
      pending := position
      inspected } := {
    prefix_nonnegative := invariant.current_bounds.1.trans invariant.current_bounds.2.1
    prefix_within := invariant.current_bounds.2.2
    prefix_free := free
    saved := invariant.certificate.saved }
  constructor
  · exact certificate
  · exact bounds
  · rw [nodeSame]
    exact invariant.pending_depth top topLive
  · exact matching
  · intro existsBit
    have inherited : (stackAt prior top).existence = true := by rw [← nodeSame]; exact existsBit
    obtain ⟨parameter, domain, root, upper⟩ := invariant.pending_existence top topLive inherited
    have lower : real node.interval.lower ≤ parameter := by
      rw [matching]
      exact prefix_before_root free domain root
    refine ⟨parameter, ⟨lower, ?_⟩, root⟩
    simpa only [nodeSame] using upper
  · dsimp only
    omega
  · intro index live
    have oldLive : index.val < prior.pending.val := by dsimp only at live; omega
    exact invariant.pending_bounds index oldLive
  · intro index live
    have oldLive : index.val < prior.pending.val := by dsimp only at live; omega
    exact invariant.pending_depth index oldLive
  · intro index live bit
    have oldLive : index.val < prior.pending.val := by dsimp only at live; omega
    exact invariant.pending_existence index oldLive bit
  · intro parameter domain root
    rcases invariant.roots_covered parameter domain root with within | ⟨index, live, within⟩
    · exact False.elim (excluded parameter within root)
    · by_cases atTop : index.val = position.val
      · have sameIndex : index = top := Fin.ext atTop
        apply Or.inl
        simpa only [sameIndex, ← nodeSame] using within
      · apply Or.inr
        refine ⟨index, ?_, within⟩
        dsimp only
        omega
  · exact inspectedBound

#print axioms miss_after_exclusion
#print axioms pop_after_exclusion

end Navier.FreeSurfaceGeometrySource.Preservation
