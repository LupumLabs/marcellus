import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nodal cutoffs for local energy tests

The cutoff is one on the closed ball of radius `width` and vanishes outside the
open ball of twice that radius. The cell estimates use the metric diameter of the
whole element, so they cover its edges and its interior as well as its vertices.
-/

namespace Max.RemeshingCutoffSupport

set_option autoImplicit false

variable {X : Type*} [PseudoMetricSpace X] {center u v : X} {width : ℝ}

/-- The value assigned to a coarse node by the radial piecewise linear profile. -/
noncomputable def nodalCutoff (center : X) (width : ℝ) (v : X) : ℝ :=
  max 0 (min 1 (2 - dist v center / width))

theorem nodalCutoff_mem_Icc (center : X) (width : ℝ) (v : X) :
    nodalCutoff center width v ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem nodalCutoff_eq_one_iff (hw : 0 < width) :
    nodalCutoff center width v = 1 ↔ dist v center ≤ width := by
  constructor
  · intro one
    by_contra! outside
    have far : 1 < dist v center / width := (lt_div_iff₀ hw).mpr (by simpa using outside)
    have smaller : nodalCutoff center width v < 1 :=
      max_lt zero_lt_one ((min_le_right _ _).trans_lt (by linarith))
    exact smaller.ne one
  · intro inside
    have near : dist v center / width ≤ 1 := (div_le_iff₀ hw).mpr (by simpa using inside)
    have top : 1 ≤ 2 - dist v center / width := by linarith
    simp only [nodalCutoff, min_eq_left top, max_eq_right zero_le_one]

theorem nodalCutoff_pos_iff (hw : 0 < width) :
    0 < nodalCutoff center width v ↔ dist v center < 2 * width := by
  simp [nodalCutoff, div_lt_iff₀ hw]

theorem nodalCutoff_eq_zero_iff (hw : 0 < width) :
    nodalCutoff center width v = 0 ↔ 2 * width ≤ dist v center := by
  have nonneg := (nodalCutoff_mem_Icc center width v).1
  rw [← not_lt, ← nodalCutoff_pos_iff hw, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h nonneg⟩

/-- Clipping the profile preserves its Lipschitz bound across both cutoff radii. -/
theorem abs_nodalCutoff_sub_le (hw : 0 < width) (u v center : X) :
    |nodalCutoff center width u - nodalCutoff center width v| ≤ dist u v / width := by
  let a := 2 - dist u center / width
  let b := 2 - dist v center / width
  calc
    _ ≤ |min 1 a - min 1 b| := by
      change |max 0 (min 1 a) - max 0 (min 1 b)| ≤ _
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 a - min 1 b))] using
        abs_max_sub_max_le_max (0 : ℝ) (min 1 a) 0 (min 1 b)
    _ ≤ |a - b| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] using
        abs_min_sub_min_le_max (1 : ℝ) a 1 b
    _ = |dist u center - dist v center| / width := by
      rw [show a - b = (dist v center - dist u center) / width by dsimp [a, b]; ring,
        abs_div, abs_of_pos hw, abs_sub_comm]
    _ ≤ dist u v / width := div_le_div_of_nonneg_right (abs_dist_sub_le u v center) hw.le

/-- If a cell touches the inner region, the diameter allowance puts every node on the plateau. -/
theorem nodalCutoff_eq_one_on_touching_cell (hw : 0 < width) {cell : Set X}
    (bounded : Bornology.IsBounded cell) {inner diamBound : ℝ}
    (touch : ∃ p ∈ cell, dist p center ≤ inner) (diameter : Metric.diam cell ≤ diamBound)
    (fits : inner + diamBound ≤ width) :
    ∀ v ∈ cell, nodalCutoff center width v = 1 := by
  obtain ⟨p, hp, near⟩ := touch
  intro v hv
  apply (nodalCutoff_eq_one_iff hw).mpr
  calc
    dist v center ≤ dist v p + dist p center := dist_triangle _ _ _
    _ ≤ diamBound + inner :=
      add_le_add ((Metric.dist_le_diam_of_mem bounded hv hp).trans diameter) near
    _ = inner + diamBound := add_comm _ _
    _ ≤ width := fits

/-- A positive node bounds the distance to the center of every point of its cell. -/
theorem cell_subset_ball_of_pos (hw : 0 < width) {cell : Set X}
    (bounded : Bornology.IsBounded cell) (hv : v ∈ cell) (active : 0 < nodalCutoff center width v) :
    cell ⊆ Metric.ball center (2 * width + Metric.diam cell) := by
  intro y hy
  calc
    dist y center ≤ dist y v + dist v center := dist_triangle _ _ _
    _ < Metric.diam cell + 2 * width := add_lt_add_of_le_of_lt
      (Metric.dist_le_diam_of_mem bounded hy hv) ((nodalCutoff_pos_iff hw).mp active)
    _ = 2 * width + Metric.diam cell := add_comm _ _

/-- A nodal difference times a barycentric gradient loses only the inverse cutoff width. -/
theorem nodalCutoff_oscillation_mul_le (hw : 0 < width) {cell : Set X}
    (bounded : Bornology.IsBounded cell) (hu : u ∈ cell) (hv : v ∈ cell)
    (hd : 0 < Metric.diam cell) {gradNorm G : ℝ} (nonneg : 0 ≤ gradNorm)
    (shape : gradNorm ≤ G / Metric.diam cell) :
    |nodalCutoff center width u - nodalCutoff center width v| * gradNorm ≤ G / width := by
  have osc := (abs_nodalCutoff_sub_le hw u v center).trans
    (div_le_div_of_nonneg_right (Metric.dist_le_diam_of_mem bounded hu hv) hw.le)
  calc
    _ ≤ Metric.diam cell / width * gradNorm := mul_le_mul_of_nonneg_right osc nonneg
    _ = (gradNorm * Metric.diam cell) / width := by ring
    _ ≤ G / width := div_le_div_of_nonneg_right ((le_div_iff₀ hd).mp shape) hw.le

end Max.RemeshingCutoffSupport

/-- info: 'Max.RemeshingCutoffSupport.nodalCutoff_eq_one_on_touching_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCutoffSupport.nodalCutoff_eq_one_on_touching_cell

/-- info: 'Max.RemeshingCutoffSupport.cell_subset_ball_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCutoffSupport.cell_subset_ball_of_pos

/-- info: 'Max.RemeshingCutoffSupport.nodalCutoff_oscillation_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCutoffSupport.nodalCutoff_oscillation_mul_le
