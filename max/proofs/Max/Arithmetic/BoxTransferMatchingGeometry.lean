import Max.Arithmetic.BoxTransferAssembly

/-! Incidence determines the volume coefficients of matching box grids. -/

namespace Max.BoxTransferMatchingGeometry

open Aeneas Aeneas.Std MaxBoxTransferSource.transfer
open Max.BoxTransferAssembly Max.BoxTransferGeometry Max.RegisteredBoxTransfer

set_option autoImplicit false

private theorem matched_wing (a b : Nat) (width : a < b) (rising : Bool) :
    wingAverage a b a b rising = 1 / 2 := by
  have gap : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast width.ne')
  have line : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume (a : ℝ) b :=
    continuous_id.intervalIntegrable _ _
  have constant (r : ℝ) : IntervalIntegrable (fun _ : ℝ => r) MeasureTheory.volume (a : ℝ) b :=
    continuous_const.intervalIntegrable _ _
  simp only [wingAverage, max_self, min_self, if_pos width, intervalIntegral.integral_div]
  cases rising
  · simp only [Bool.false_eq_true, if_false, intervalIntegral.integral_sub (constant b) line,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [gap]
    ring
  · simp only [if_true, intervalIntegral.integral_sub line (constant a),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [gap]
    ring

private theorem disjoint_wing (a b low high : Nat) (rising : Bool)
    (disjoint : b ≤ low ∨ high ≤ a) : wingAverage a b low high rising = 0 := by
  have empty : ¬ max a low < min b high := by
    rcases disjoint with h | h
    · exact not_lt.mpr ((min_le_left ..).trans (h.trans (le_max_right ..)))
    · exact not_lt.mpr ((min_le_right ..).trans (h.trans (le_max_left ..)))
  simp [wingAverage, empty]

private theorem matching_grid_hat (g : Nat → Nat) (monotone : Monotone g)
    (last hat interval : Nat) (beforeLast : interval < last) (width : g interval < g (interval + 1)) :
    hatAverage (g (hat - 1)) (g hat) (g (min (hat + 1) last)) (g interval) (g (interval + 1)) =
      if hat = interval ∨ hat = interval + 1 then 1 / 2 else 0 := by
  unfold hatAverage
  by_cases atLeft : hat = interval
  · subst hat
    rw [min_eq_left (by omega : interval + 1 ≤ last),
      disjoint_wing _ _ _ _ _ (Or.inl le_rfl), matched_wing _ _ width]
    simp
  by_cases atRight : hat = interval + 1
  · subst hat
    rw [show interval + 1 - 1 = interval by omega, matched_wing _ _ width,
      disjoint_wing _ _ _ _ _ (Or.inr le_rfl)]
    simp
  rw [if_neg (by tauto)]
  by_cases below : hat < interval
  · have rightBound : min (hat + 1) last ≤ interval := (min_le_left ..).trans (by omega)
    rw [disjoint_wing _ _ _ _ _ (Or.inl (monotone below.le)),
      disjoint_wing _ _ _ _ _ (Or.inl (monotone rightBound)), add_zero]
  · have leftBound : interval + 1 ≤ hat - 1 := by omega
    rw [disjoint_wing _ _ _ _ _ (Or.inr (monotone leftBound)),
      disjoint_wing _ _ _ _ _ (Or.inr (monotone (by omega))), add_zero]

private def clampedTick (grid : Slice U16) (i : Nat) : Nat :=
  tick grid (min i (grid.length - 1))

private theorem clampedTick_monotone (grid : Slice U16) (valid : ValidGrid grid) :
    Monotone (clampedTick grid) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold clampedTick
  by_cases beforeLast : i + 1 < grid.length
  · rw [min_eq_left (by omega : i ≤ grid.length - 1),
      min_eq_left (by omega : i + 1 ≤ grid.length - 1)]
    exact (valid.ordered i beforeLast).le
  · have lastBound : grid.length - 1 ≤ i := by omega
    rw [min_eq_right lastBound, min_eq_right (by omega : grid.length - 1 ≤ i + 1)]

private theorem matching_average (grid : Slice U16) (valid : ValidGrid grid)
    (hat interval : Nat) (hatBound : hat < grid.length) (intervalBound : interval + 1 < grid.length) :
    (overlapAt (grid.val.map UScalar.val) (grid.val.map UScalar.val) hat interval).average =
      if hat = interval ∨ hat = interval + 1 then 1 / 2 else 0 := by
  have hatLast : hat ≤ grid.length - 1 := by omega
  have intervalLast : interval + 1 ≤ grid.length - 1 := by omega
  have beforeLast : interval < grid.length - 1 := by omega
  have width : clampedTick grid interval < clampedTick grid (interval + 1) := by
    unfold clampedTick
    rw [min_eq_left beforeLast.le, min_eq_left intervalLast]
    exact valid.ordered interval intervalBound
  have size : (grid.val.map UScalar.val).length - 1 = grid.length - 1 := by
    simp [Slice.length]
  have lookup (i : Nat) (bound : i ≤ grid.length - 1) :
      ((grid.val.map UScalar.val)[i]?).getD 0 = clampedTick grid i := by
    rw [clampedTick, min_eq_left bound, List.getElem?_map]
    cases h : grid.val[i]? <;> simp [tick, h]
  unfold overlapAt OverlapGeometry.average
  simp only [size, lookup (hat - 1) (by omega), lookup hat hatLast,
    lookup _ (min_le_right ..), lookup interval beforeLast.le, lookup (interval + 1) intervalLast]
  exact matching_grid_hat _ (clampedTick_monotone grid valid) _ hat interval beforeLast width

/-- The hat index and lower interval index on a coordinate of a matching grid. -/
def knotInterval (face edge : BoxIndex) (d : Dimension) : Nat × Nat :=
  if d = axis face.axis then (lowerKnot face d, lowerKnot edge d)
  else (lowerKnot edge d, lowerKnot face d)

/-- The hat is centered at an endpoint of the interval. -/
def Touches (indices : Nat × Nat) : Prop := indices.1 = indices.2 ∨ indices.1 = indices.2 + 1

instance (indices : Nat × Nat) : Decidable (Touches indices) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- For matching grids, an aligned face and edge contribute one eighth exactly
when the hat on each coordinate is centered at an interval endpoint. -/
theorem matching_volume (grid : Dimension → Slice U16) (valid : ∀ d, ValidGrid (grid d))
    (face edge : BoxIndex) (bounds : axis face.axis = axis edge.axis → PairBounds grid grid face edge) :
    volumeCoefficient (gridKnots grid) (gridKnots grid) face edge =
      if axis face.axis = axis edge.axis ∧ ∀ d, Touches (knotInterval face edge d) then 1 / 8 else 0 := by
  by_cases aligned : axis face.axis = axis edge.axis
  · have average (d : Dimension) : (overlapGeometry (gridKnots grid) (gridKnots grid) face edge d).average =
        if Touches (knotInterval face edge d) then 1 / 2 else 0 := by
      have geometry : overlapGeometry (gridKnots grid) (gridKnots grid) face edge d =
          overlapAt (gridKnots grid d) (gridKnots grid d)
            (knotInterval face edge d).1 (knotInterval face edge d).2 := by
        unfold overlapGeometry knotInterval
        split <;> rfl
      have indexBounds : (knotInterval face edge d).1 < (grid d).length ∧
          (knotInterval face edge d).2 + 1 < (grid d).length := by
        have slots := bounds aligned d
        by_cases normal : d = axis face.axis
        · rw [if_pos normal] at slots
          simpa only [knotInterval, if_pos normal] using slots
        · rw [if_neg normal] at slots
          simpa only [knotInterval, if_neg normal] using slots.symm
      rw [geometry]
      exact matching_average (grid d) (valid d) _ _ indexBounds.1 indexBounds.2
    rw [volumeCoefficient, if_pos aligned, average, average, average]
    simp only [aligned, true_and]
    by_cases incident : ∀ d, Touches (knotInterval face edge d)
    · norm_num [incident, incident 0, incident 1, incident 2]
    · rw [if_neg incident]
      obtain ⟨d, misses⟩ := not_forall.mp incident
      fin_cases d
      · rw [if_neg (show ¬ Touches (knotInterval face edge 0) from misses), zero_mul, zero_mul]
      · rw [if_neg (show ¬ Touches (knotInterval face edge 1) from misses), mul_zero, zero_mul]
      · rw [if_neg (show ¬ Touches (knotInterval face edge 2) from misses), mul_zero]
  · simp [volumeCoefficient, aligned]

/-- Two matching charts with the same grid lengths have the same normalized
volume coefficients for all physical face and edge indices. -/
theorem matching_volume_eq (first second : Dimension → Slice U16)
    (firstValid : ∀ d, ValidGrid (first d)) (secondValid : ∀ d, ValidGrid (second d))
    (sizes : ∀ d, (first d).length = (second d).length) (face edge : BoxIndex)
    (bounds : axis face.axis = axis edge.axis → PairBounds first first face edge) :
    volumeCoefficient (gridKnots first) (gridKnots first) face edge =
      volumeCoefficient (gridKnots second) (gridKnots second) face edge := by
  have secondBounds (aligned : axis face.axis = axis edge.axis) :
      PairBounds second second face edge := by
    intro d
    simpa only [sizes d] using bounds aligned d
  rw [matching_volume first firstValid face edge bounds,
    matching_volume second secondValid face edge secondBounds]

end Max.BoxTransferMatchingGeometry

/-- info: 'Max.BoxTransferMatchingGeometry.matching_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferMatchingGeometry.matching_volume

/-- info: 'Max.BoxTransferMatchingGeometry.matching_volume_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferMatchingGeometry.matching_volume_eq
