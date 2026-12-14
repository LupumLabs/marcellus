import Navier.FreeSurfaceGeometrySource.State

/-! Record updates for the two actually implemented monotone refinements.
The nonpositive midpoint retains contact at that midpoint in the closed left
half; the positive midpoint excludes the entire closed left half. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Monotone

open free_surface.geometry Arithmetic SearchMeaning State

private theorem middle_inside {interval : Interval} {middle : I128}
    (between : interval.lower.val ≤ middle.val ∧ middle.val ≤ interval.upper.val) : In interval (real middle) :=
  ⟨div_le_div_of_nonneg_right (by exact_mod_cast between.1) scale_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast between.2) scale_pos.le⟩

theorem refine_right {query : Query} {prior : search.Search} {middle : I128} {depth : U8} {inspected : U16}
    (invariant : Invariant query prior)
    (between : prior.current.interval.lower.val ≤ middle.val ∧ middle.val ≤ prior.current.interval.upper.val)
    (existence : Exists query prior.current.interval)
    (decreasing : StrictAntiOn (Meaning.clearance query.graph query.words)
      (Set.Icc (real prior.current.interval.lower) (real prior.current.interval.upper)))
    (positiveMiddle : 0 < Meaning.clearance query.graph query.words (real middle))
    (depthBound : depth.val ≤ 24) (inspectedBound : inspected.val ≤ 128) :
    Invariant query { prior with
      current := { interval := { lower := middle, upper := prior.current.interval.upper }, depth, existence := true }
      «prefix» := middle
      existence := some prior.current.interval
      inspected } := by
  have within := middle_inside between
  have excluded := Signs.positive_midpoint_excludes_left decreasing within positiveMiddle
  have earlier : PrefixFree query prior.current.interval.lower := by
    rw [invariant.current_prefix]
    exact invariant.certificate.prefix_free
  have free : PrefixFree query middle := Signs.prefix_extend
    (interval := { lower := prior.current.interval.lower, upper := middle }) earlier excluded
  have root := Signs.exists_after_positive_midpoint decreasing within positiveMiddle existence
  constructor
  · constructor
    · change 0 ≤ middle.val
      exact invariant.current_bounds.1.trans between.1
    · exact between.2.trans invariant.current_bounds.2.2
    · exact free
    · exact ⟨invariant.current_bounds, existence⟩
  · change 0 ≤ middle.val ∧ middle.val ≤ prior.current.interval.upper.val ∧
      prior.current.interval.upper.val ≤ query.ray.cutoff.val
    exact ⟨invariant.current_bounds.1.trans between.1, between.2, invariant.current_bounds.2.2⟩
  · exact depthBound
  · rfl
  · intro _
    exact root
  · exact invariant.pending_bound
  · exact invariant.pending_bounds
  · exact invariant.pending_depth
  · exact invariant.pending_existence
  · intro parameter domain equal
    rcases invariant.roots_covered parameter domain equal with oldWithin | ⟨index, live, oldWithin⟩
    · apply Or.inl
      have afterMiddle : real middle ≤ parameter := by
        by_contra before
        exact excluded parameter ⟨oldWithin.1, (lt_of_not_ge before).le⟩ equal
      exact ⟨afterMiddle, oldWithin.2⟩
    · exact Or.inr ⟨index, live, oldWithin⟩
  · exact inspectedBound

theorem refine_left {query : Query} {prior : search.Search} {middle : I128} {depth : U8} {inspected : U16}
    (invariant : Invariant query prior)
    (between : prior.current.interval.lower.val ≤ middle.val ∧ middle.val ≤ prior.current.interval.upper.val)
    (existence : Exists query prior.current.interval)
    (decreasing : StrictAntiOn (Meaning.clearance query.graph query.words)
      (Set.Icc (real prior.current.interval.lower) (real prior.current.interval.upper)))
    (nonpositiveMiddle : Meaning.clearance query.graph query.words (real middle) ≤ 0)
    (depthBound : depth.val ≤ 24) (inspectedBound : inspected.val ≤ 128) :
    Invariant query { prior with
      current := { interval := { lower := prior.current.interval.lower, upper := middle }, depth, existence := true }
      existence := some prior.current.interval
      inspected } := by
  have within := middle_inside between
  have root := Signs.exists_before_nonpositive_midpoint decreasing within nonpositiveMiddle existence
  constructor
  · constructor
    · exact invariant.certificate.prefix_nonnegative
    · exact invariant.certificate.prefix_within
    · exact invariant.certificate.prefix_free
    · exact ⟨invariant.current_bounds, existence⟩
  · change 0 ≤ prior.current.interval.lower.val ∧ prior.current.interval.lower.val ≤ middle.val ∧
      middle.val ≤ query.ray.cutoff.val
    exact ⟨invariant.current_bounds.1, between.1, between.2.trans invariant.current_bounds.2.2⟩
  · exact depthBound
  · exact invariant.current_prefix
  · intro _
    exact root
  · exact invariant.pending_bound
  · exact invariant.pending_bounds
  · exact invariant.pending_depth
  · exact invariant.pending_existence
  · intro parameter domain equal
    rcases invariant.roots_covered parameter domain equal with oldWithin | ⟨index, live, oldWithin⟩
    · apply Or.inl
      have beforeMiddle : parameter ≤ real middle := by
        by_contra afterMiddle
        exact Signs.nonpositive_midpoint_excludes_after decreasing within nonpositiveMiddle oldWithin
          (lt_of_not_ge afterMiddle) equal
      exact ⟨oldWithin.1, beforeMiddle⟩
    · exact Or.inr ⟨index, live, oldWithin⟩
  · exact inspectedBound

#print axioms refine_right
#print axioms refine_left

end Navier.FreeSurfaceGeometrySource.Monotone
