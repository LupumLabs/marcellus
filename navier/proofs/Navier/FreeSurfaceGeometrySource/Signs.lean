import Navier.FreeSurfaceGeometrySource.SearchMeaning
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Existence and strict exclusion from concrete enclosed values. Containing
zero alone is never promoted to a root or a first intersection. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Signs

open free_surface.geometry Arithmetic SearchMeaning

theorem positive {interval : Interval} {value : ℝ}
    (inside : Contains interval value) (lowerPositive : 0 < interval.lower.val) : 0 < value := by
  have lowerReal : (0 : ℝ) < interval.lower.val := by exact_mod_cast lowerPositive
  nlinarith only [inside.1, lowerReal, scale_pos]

theorem negative {interval : Interval} {value : ℝ}
    (inside : Contains interval value) (upperNegative : interval.upper.val < 0) : value < 0 := by
  have upperReal : (interval.upper.val : ℝ) < 0 := by exact_mod_cast upperNegative
  nlinarith only [inside.2, upperReal, scale_pos]

theorem nonpositive {interval : Interval} {value : ℝ}
    (inside : Contains interval value) (upperNonpositive : interval.upper.val ≤ 0) : value ≤ 0 := by
  have upperReal : (interval.upper.val : ℝ) ≤ 0 := by exact_mod_cast upperNonpositive
  nlinarith only [inside.2, upperReal, scale_pos]

theorem nonnegative {interval : Interval} {value : ℝ}
    (inside : Contains interval value) (lowerNonnegative : 0 ≤ interval.lower.val) : 0 ≤ value := by
  have lowerReal : (0 : ℝ) ≤ interval.lower.val := by exact_mod_cast lowerNonnegative
  nlinarith only [inside.1, lowerReal, scale_pos]

theorem exact_zero {interval : Interval} {value : ℝ}
    (inside : Contains interval value) (lowerZero : interval.lower.val = 0)
    (upperZero : interval.upper.val = 0) : value = 0 := by
  have zeroProduct : value*scale = 0 := by
    have lower := inside.1
    have upper := inside.2
    rw [lowerZero] at lower
    rw [upperZero] at upper
    simpa using le_antisymm upper lower
  exact (mul_eq_zero.mp zeroProduct).resolve_right (ne_of_gt scale_pos)

theorem excludes_range {query : Query} {interval range : Interval}
    (enclosed : ∀ parameter, In interval parameter →
      Contains range (Meaning.clearance query.graph query.words parameter))
    (separated : 0 < range.lower.val ∨ range.upper.val < 0) : Excluded query interval := by
  intro parameter within root
  rcases separated with below | above
  · have strictlyPositive := positive (enclosed parameter within) below
    exact (ne_of_gt strictlyPositive) root
  · have strictlyNegative := negative (enclosed parameter within) above
    exact (ne_of_lt strictlyNegative) root

theorem exact_sample_exists {query : Query} {interval sample : Interval} {parameter : ℝ}
    (within : In interval parameter)
    (enclosed : Contains sample (Meaning.clearance query.graph query.words parameter))
    (lowerZero : sample.lower.val = 0) (upperZero : sample.upper.val = 0) : Exists query interval :=
  ⟨parameter, within, exact_zero enclosed lowerZero upperZero⟩

theorem crossing_exists {query : Query} {interval first last : Interval}
    (ordered : interval.lower.val ≤ interval.upper.val)
    (firstInside : Contains first (Meaning.clearance query.graph query.words (real interval.lower)))
    (lastInside : Contains last (Meaning.clearance query.graph query.words (real interval.upper)))
    (crossed : (0 < first.lower.val ∧ last.upper.val ≤ 0) ∨
      (first.upper.val < 0 ∧ 0 ≤ last.lower.val)) : Exists query interval := by
  rcases crossed with down | up
  · exact exists_of_endpoint_signs ordered (positive firstInside down.1).le (nonpositive lastInside down.2)
  · have realOrdered : real interval.lower ≤ real interval.upper :=
      div_le_div_of_nonneg_right (by exact_mod_cast ordered) scale_pos.le
    obtain ⟨parameter, within, root⟩ := intermediate_value_Icc realOrdered
      (clearance_continuous query).continuousOn ⟨(negative firstInside up.1).le, nonnegative lastInside up.2⟩
    exact ⟨parameter, within, root⟩

theorem strictly_decreasing {query : Query} {interval derivative : Interval}
    (enclosed : ∀ parameter, In interval parameter →
      Contains derivative (Meaning.derivative query.graph query.words parameter))
    (upperNegative : derivative.upper.val < 0) :
    StrictAntiOn (Meaning.clearance query.graph query.words)
      (Set.Icc (real interval.lower) (real interval.upper)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (clearance_continuous query).continuousOn
  intro parameter within
  rw [(Calculus.clearance_deriv query.graph query.words parameter).deriv]
  have closed : parameter ∈ Set.Icc (real interval.lower) (real interval.upper) :=
    (interior_subset (s := Set.Icc (real interval.lower) (real interval.upper))) within
  exact negative (enclosed parameter closed) upperNegative

theorem prefix_extend {query : Query} {interval : Interval}
    (before : PrefixFree query interval.lower) (excluded : Excluded query interval) :
    PrefixFree query interval.upper := by
  intro parameter nonnegative earlier root
  by_cases left : parameter < real interval.lower
  · exact before parameter nonnegative left root
  · exact excluded parameter ⟨le_of_not_gt left, earlier.le⟩ root

theorem positive_midpoint_excludes_left {query : Query} {interval : Interval} {middle : I128}
    (decreasing : StrictAntiOn (Meaning.clearance query.graph query.words)
      (Set.Icc (real interval.lower) (real interval.upper)))
    (within : In interval (real middle))
    (positiveMiddle : 0 < Meaning.clearance query.graph query.words (real middle)) :
    Excluded query { lower := interval.lower, upper := middle } := by
  intro parameter left root
  have withinCurrent : In interval parameter := ⟨left.1, left.2.trans within.2⟩
  have comparison := decreasing.antitoneOn withinCurrent within left.2
  exact (ne_of_gt (positiveMiddle.trans_le comparison)) root

theorem nonpositive_midpoint_excludes_after {query : Query} {interval : Interval} {middle : I128}
    (decreasing : StrictAntiOn (Meaning.clearance query.graph query.words)
      (Set.Icc (real interval.lower) (real interval.upper)))
    (within : In interval (real middle))
    (nonpositiveMiddle : Meaning.clearance query.graph query.words (real middle) ≤ 0)
    {parameter : ℝ} (withinCurrent : In interval parameter) (afterMiddle : real middle < parameter) :
    ¬ Root query parameter := by
  have comparison := decreasing within withinCurrent afterMiddle
  exact ne_of_lt (comparison.trans_le nonpositiveMiddle)

theorem exists_after_positive_midpoint {query : Query} {interval : Interval} {middle : I128}
    (decreasing : StrictAntiOn (Meaning.clearance query.graph query.words)
      (Set.Icc (real interval.lower) (real interval.upper)))
    (within : In interval (real middle))
    (positiveMiddle : 0 < Meaning.clearance query.graph query.words (real middle))
    (existence : Exists query interval) : Exists query { lower := middle, upper := interval.upper } := by
  obtain ⟨parameter, inside, root⟩ := existence
  have excluded := positive_midpoint_excludes_left decreasing within positiveMiddle
  have afterMiddle : real middle ≤ parameter := by
    by_contra before
    exact excluded parameter ⟨inside.1, (lt_of_not_ge before).le⟩ root
  exact ⟨parameter, ⟨afterMiddle, inside.2⟩, root⟩

theorem exists_before_nonpositive_midpoint {query : Query} {interval : Interval} {middle : I128}
    (decreasing : StrictAntiOn (Meaning.clearance query.graph query.words)
      (Set.Icc (real interval.lower) (real interval.upper)))
    (within : In interval (real middle))
    (nonpositiveMiddle : Meaning.clearance query.graph query.words (real middle) ≤ 0)
    (existence : Exists query interval) : Exists query { lower := interval.lower, upper := middle } := by
  obtain ⟨parameter, inside, root⟩ := existence
  have beforeMiddle : parameter ≤ real middle := by
    by_contra afterMiddle
    exact nonpositive_midpoint_excludes_after decreasing within nonpositiveMiddle inside
      (lt_of_not_ge afterMiddle) root
  exact ⟨parameter, ⟨inside.1, beforeMiddle⟩, root⟩

#print axioms positive_midpoint_excludes_left
#print axioms nonpositive_midpoint_excludes_after
#print axioms exists_after_positive_midpoint
#print axioms exists_before_nonpositive_midpoint
#print axioms exact_zero
#print axioms excludes_range
#print axioms exact_sample_exists
#print axioms crossing_exists
#print axioms strictly_decreasing
#print axioms prefix_extend

end Navier.FreeSurfaceGeometrySource.Signs
