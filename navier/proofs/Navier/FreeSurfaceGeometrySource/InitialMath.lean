import Navier.FreeSurfaceGeometrySource.SearchMeaning

/-! Height-window consequences of concrete endpoint equations. The actual
initial function supplies these equations in `Initial`; this module supplies no
runtime validity input and substitutes no search or division algorithm. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.InitialMath

open free_surface.geometry Arithmetic SearchMeaning

structure Data where
  down : Interval
  lowerNumerator : I128
  upperNumerator : I128
  lowerDivision : Interval
  upperDivision : Interval
  lower : I128
  upper : I128

def Data.interval (data : Data) : Interval := { lower := data.lower, upper := data.upper }

structure Equations (query : Query) (data : Data) : Prop where
  down : Contains data.down (-Meaning.direction query.words 2)
  positive : 0 < data.down.lower.val
  lowerNumerator : data.lowerNumerator.val = (Arrays.at3 query.ray.origin 2).lower.val-query.graph.height.val
  upperNumerator : data.upperNumerator.val = (Arrays.at3 query.ray.origin 2).upper.val+query.graph.height.val
  lowerDivision : Contains data.lowerDivision (real data.lowerNumerator / real data.down.upper)
  upperDivision : Contains data.upperDivision (real data.upperNumerator / real data.down.lower)
  lower : data.lower.val = min (max data.lowerDivision.lower.val 0) query.ray.cutoff.val
  upper : data.upper.val = min data.upperDivision.upper.val query.ray.cutoff.val
  ordered : data.lower.val ≤ data.upper.val

theorem root_vertical {query : Query} (facts : Facts query) {parameter : ℝ}
    (root : Root query parameter) :
    -(query.graph.height.val : ℝ) ≤ Meaning.position query.words parameter 2*scale ∧
      Meaning.position query.words parameter 2*scale ≤ query.graph.height.val := by
  have height := height_bound facts.graph
    (Meaning.position query.words parameter 0) (Meaning.position query.words parameter 1)
  have same : Meaning.position query.words parameter 2 = Meaning.height query.graph
      (Meaning.position query.words parameter 0) (Meaning.position query.words parameter 1) := by
    have equal : Meaning.position query.words parameter 2-Meaning.height query.graph
        (Meaning.position query.words parameter 0) (Meaning.position query.words parameter 1) = 0 := root
    linarith only [equal]
  have absolute : |Meaning.position query.words parameter 2*scale| ≤ query.graph.height.val := by
    rw [abs_mul, abs_of_pos scale_pos, same]
    exact height
  exact abs_le.mp absolute

private theorem quotient_value (numerator denominator : I128) :
    real numerator / real denominator = (numerator.val : ℝ)/(denominator.val : ℝ) := by
  unfold real
  field_simp [ne_of_gt scale_pos]

theorem raw_root_bounds {query : Query} {data : Data} (facts : Facts query)
    (equations : Equations query data) {parameter : ℝ}
    (nonnegative : 0 ≤ parameter) (root : Root query parameter) :
    real data.lowerDivision.lower ≤ parameter ∧ parameter ≤ real data.upperDivision.upper := by
  have vertical := root_vertical facts root
  have originLower := (facts.ray.origin 2).1
  have originUpper := (facts.ray.origin 2).2
  have downLower := equations.down.1
  have downUpper := equations.down.2
  have downPositive : (0 : ℝ) < data.down.lower.val := by exact_mod_cast equations.positive
  have upperPositive : (0 : ℝ) < data.down.upper.val := by
    have ordered : (data.down.lower.val : ℝ) ≤ data.down.upper.val := by
      exact_mod_cast contains_ordered equations.down
    exact downPositive.trans_le ordered
  have lowerNumerator : (data.lowerNumerator.val : ℝ) =
      (Arrays.at3 query.ray.origin 2).lower.val-(query.graph.height.val : ℝ) := by
    exact_mod_cast equations.lowerNumerator
  have upperNumerator : (data.upperNumerator.val : ℝ) =
      (Arrays.at3 query.ray.origin 2).upper.val+(query.graph.height.val : ℝ) := by
    exact_mod_cast equations.upperNumerator
  have downUpperScaled := mul_le_mul_of_nonneg_right downUpper nonnegative
  have downLowerScaled := mul_le_mul_of_nonneg_right downLower nonnegative
  have position : Meaning.position query.words parameter 2*scale =
      Meaning.origin query.words 2*scale-(-Meaning.direction query.words 2*scale)*parameter := by
    unfold Meaning.position
    ring
  have lowerProduct : (data.lowerNumerator.val : ℝ) ≤ (data.down.upper.val : ℝ)*parameter := by
    nlinarith only [vertical.2, originLower, lowerNumerator, downUpperScaled, position]
  have upperProduct : (data.down.lower.val : ℝ)*parameter ≤ data.upperNumerator.val := by
    nlinarith only [vertical.1, originUpper, upperNumerator, downLowerScaled, position]
  have lowerRatio : real data.lowerNumerator / real data.down.upper ≤ parameter := by
    rw [quotient_value]
    exact (div_le_iff₀ upperPositive).mpr (by simpa only [mul_comm] using lowerProduct)
  have upperRatio : parameter ≤ real data.upperNumerator / real data.down.lower := by
    rw [quotient_value]
    exact (le_div_iff₀ downPositive).mpr (by simpa only [mul_comm] using upperProduct)
  exact ⟨((div_le_iff₀ scale_pos).mpr equations.lowerDivision.1).trans lowerRatio,
    upperRatio.trans ((le_div_iff₀ scale_pos).mpr equations.upperDivision.2)⟩

theorem shape {query : Query} {data : Data} (facts : Facts query) (equations : Equations query data) :
    0 ≤ data.lower.val ∧ data.lower.val ≤ data.upper.val ∧ data.upper.val ≤ query.ray.cutoff.val := by
  refine ⟨?_, equations.ordered, ?_⟩
  · rw [equations.lower]
    exact le_min (le_max_right _ _) facts.cutoff_nonnegative
  · rw [equations.upper]
    exact min_le_right _ _

theorem captures {query : Query} {data : Data} (facts : Facts query)
    (equations : Equations query data) {parameter : ℝ}
    (domain : Domain query parameter) (root : Root query parameter) : In data.interval parameter := by
  have raw := raw_root_bounds facts equations domain.1 root
  have lowerScaled : (data.lowerDivision.lower.val : ℝ) ≤ parameter*scale :=
    (div_le_iff₀ scale_pos).mp raw.1
  have upperScaled : parameter*scale ≤ (data.upperDivision.upper.val : ℝ) :=
    (le_div_iff₀ scale_pos).mp raw.2
  have cutoffScaled : parameter*scale ≤ (query.ray.cutoff.val : ℝ) :=
    (le_div_iff₀ scale_pos).mp domain.2
  have lowerMin : data.lower.val ≤ max data.lowerDivision.lower.val 0 := by
    rw [equations.lower]
    exact min_le_left _ _
  have lowerMinReal : (data.lower.val : ℝ) ≤ max (data.lowerDivision.lower.val : ℝ) 0 := by
    exact_mod_cast lowerMin
  have upperMinReal : (data.upper.val : ℝ) =
      min (data.upperDivision.upper.val : ℝ) (query.ray.cutoff.val : ℝ) := by
    exact_mod_cast equations.upper
  constructor
  · apply (div_le_iff₀ scale_pos).mpr
    exact lowerMinReal.trans (max_le lowerScaled (mul_nonneg domain.1 scale_pos.le))
  · apply (le_div_iff₀ scale_pos).mpr
    change parameter*scale ≤ (data.upper.val : ℝ)
    rw [upperMinReal]
    exact le_min upperScaled cutoffScaled

theorem prefix_free {query : Query} {data : Data} (facts : Facts query)
    (equations : Equations query data) : PrefixFree query data.lower := by
  intro parameter nonnegative before root
  have upperInteger : data.lower.val ≤ query.ray.cutoff.val :=
    equations.ordered.trans (shape facts equations).2.2
  have upperReal : real data.lower ≤ real query.ray.cutoff :=
    div_le_div_of_nonneg_right (by exact_mod_cast upperInteger) scale_pos.le
  have captured := captures facts equations ⟨nonnegative, before.le.trans upperReal⟩ root
  exact (not_lt_of_ge captured.1) before

theorem upper_clearance {query : Query} {data : Data} (facts : Facts query)
    (equations : Equations query data) (nonnegative : 0 ≤ real data.upperDivision.upper) :
    Meaning.clearance query.graph query.words (real data.upperDivision.upper) ≤ 0 := by
  have originUpper := (facts.ray.origin 2).2
  have downLower := equations.down.1
  have downPositive : (0 : ℝ) < data.down.lower.val := by exact_mod_cast equations.positive
  have upperRatio : (data.upperNumerator.val : ℝ)/(data.down.lower.val : ℝ) ≤
      real data.upperDivision.upper := by
    rw [← quotient_value]
    exact (le_div_iff₀ scale_pos).mpr equations.upperDivision.2
  have ratioProduct := (div_le_iff₀ downPositive).mp upperRatio
  have downProduct := mul_le_mul_of_nonneg_right downLower nonnegative
  have upperNumerator : (data.upperNumerator.val : ℝ) =
      (Arrays.at3 query.ray.origin 2).upper.val+(query.graph.height.val : ℝ) := by
    exact_mod_cast equations.upperNumerator
  have etaBound := height_bound facts.graph
    (Meaning.position query.words (real data.upperDivision.upper) 0)
    (Meaning.position query.words (real data.upperDivision.upper) 1)
  have etaLower := mul_le_mul_of_nonneg_right
    (neg_le_abs (Meaning.height query.graph
      (Meaning.position query.words (real data.upperDivision.upper) 0)
      (Meaning.position query.words (real data.upperDivision.upper) 1))) scale_pos.le
  have etaScaledLower : -(query.graph.height.val : ℝ) ≤
      Meaning.height query.graph (Meaning.position query.words (real data.upperDivision.upper) 0)
        (Meaning.position query.words (real data.upperDivision.upper) 1)*scale := by
    nlinarith only [etaBound, etaLower]
  have position : Meaning.position query.words (real data.upperDivision.upper) 2*scale =
      Meaning.origin query.words 2*scale-
        (-Meaning.direction query.words 2*scale)*real data.upperDivision.upper := by
    unfold Meaning.position
    ring
  have nonpositive : Meaning.clearance query.graph query.words (real data.upperDivision.upper)*scale ≤ 0 := by
    unfold Meaning.clearance
    nlinarith only [originUpper, ratioProduct, downProduct, upperNumerator, etaScaledLower, position]
  apply le_of_not_gt
  intro positive
  exact (not_lt_of_ge nonpositive) (mul_pos positive scale_pos)

theorem exists_when_closed {query : Query} {data : Data} (facts : Facts query)
    (equations : Equations query data) (within : data.upperDivision.upper.val ≤ query.ray.cutoff.val) :
    Exists query data.interval := by
  have upperSame : data.upper.val = data.upperDivision.upper.val := by
    rw [equations.upper, min_eq_left within]
  have nonnegative : 0 ≤ real data.upperDivision.upper := by
    have integerNonnegative : 0 ≤ data.upperDivision.upper.val := by
      have dataShape := shape facts equations
      omega
    exact div_nonneg (by exact_mod_cast integerNonnegative) scale_pos.le
  have final := upper_clearance facts equations nonnegative
  have first := origin_positive facts
  obtain ⟨parameter, inside, equal⟩ := intermediate_value_Icc' nonnegative
    (clearance_continuous query).continuousOn ⟨final, first.le⟩
  have cutoffWithin : real data.upperDivision.upper ≤ real query.ray.cutoff :=
    div_le_div_of_nonneg_right (by exact_mod_cast within) scale_pos.le
  exact ⟨parameter, captures facts equations ⟨inside.1, inside.2.trans cutoffWithin⟩ equal, equal⟩

private theorem affine_lower {origin direction parameter stop lower : ℝ}
    (nonnegative : 0 ≤ parameter) (within : parameter ≤ stop)
    (first : lower ≤ origin*scale) (last : lower ≤ (origin+direction*stop)*scale) :
    lower ≤ (origin+direction*parameter)*scale := by
  by_cases directionNonnegative : 0 ≤ direction
  · have offset := mul_nonneg (mul_nonneg directionNonnegative nonnegative) scale_pos.le
    nlinarith only [first, offset]
  · have change := mul_le_mul_of_nonpos_left within (le_of_not_ge directionNonnegative)
    have scaled := mul_le_mul_of_nonneg_right change scale_pos.le
    nlinarith only [last, scaled]

theorem miss_of_height_separation {query : Query} {last : Interval} {vertical : I128}
    (facts : Facts query)
    (lastInside : Contains last (Meaning.position query.words (real query.ray.cutoff) 2))
    (minimum : vertical.val = min (Arrays.at3 query.ray.origin 2).lower.val last.lower.val)
    (separated : query.graph.height.val < vertical.val) : Miss query := by
  intro parameter domain root
  have firstLower : vertical.val ≤ (Arrays.at3 query.ray.origin 2).lower.val := by
    rw [minimum]
    exact min_le_left _ _
  have lastLower : vertical.val ≤ last.lower.val := by
    rw [minimum]
    exact min_le_right _ _
  have firstLowerReal : (vertical.val : ℝ) ≤ (Arrays.at3 query.ray.origin 2).lower.val := by
    exact_mod_cast firstLower
  have firstReal : (vertical.val : ℝ) ≤ Meaning.origin query.words 2*scale :=
    firstLowerReal.trans (facts.ray.origin 2).1
  have lastLowerReal : (vertical.val : ℝ) ≤ last.lower.val := by exact_mod_cast lastLower
  have lastReal : (vertical.val : ℝ) ≤
      (Meaning.origin query.words 2+Meaning.direction query.words 2*real query.ray.cutoff)*scale :=
    lastLowerReal.trans lastInside.1
  have lower := affine_lower domain.1 domain.2 firstReal lastReal
  have verticalBound := root_vertical facts root
  have strict : (query.graph.height.val : ℝ) < vertical.val := by exact_mod_cast separated
  change (vertical.val : ℝ) ≤ Meaning.position query.words parameter 2*scale at lower
  linarith only [lower, verticalBound.2, strict]

#print axioms miss_of_height_separation
#print axioms raw_root_bounds
#print axioms captures
#print axioms prefix_free
#print axioms upper_clearance
#print axioms exists_when_closed

end Navier.FreeSurfaceGeometrySource.InitialMath
