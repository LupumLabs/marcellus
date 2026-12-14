import Navier.Channel3.CenteredIncidence
import Navier.Channel3.CenteredTransport

/-! Cell and dual divergence retain the actual closed Y incidence. No periodic
Y extension, final divergence identity or boundary energy premise is supplied. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredDivergence

open FaceTable CenteredSelectors CenteredFlux CenteredTransport CenteredIncidence
noncomputable section
local instance : DecidableEq Axis3 := Classical.decEq _

def outgoing (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (cell : Cells grid) (direction : Axis3) : ℝ :=
  ∑ face, if axis grid admitted face = direction ∧ tail grid admitted face = cell then u face else 0

def incoming (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (cell : Cells grid) (direction : Axis3) : ℝ :=
  ∑ face, if axis grid admitted face = direction ∧ head grid admitted face = cell then u face else 0

theorem tail_match (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face other : Faces grid) :
    (axis grid admitted other = axis grid admitted face ∧ tail grid admitted other = tail grid admitted face) ↔ other = face := by
  constructor
  · intro same
    exact tail_injective_component grid admitted other face same.1 same.2
  · intro same
    subst other
    exact ⟨rfl, rfl⟩

theorem head_match (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face other : Faces grid) :
    (axis grid admitted other = axis grid admitted face ∧ head grid admitted other = head grid admitted face) ↔ other = face := by
  constructor
  · intro same
    exact head_injective_component grid admitted other face same.1 same.2
  · intro same
    subst other
    exact ⟨rfl, rfl⟩

theorem outgoing_at_face (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (face : Faces grid) :
    outgoing grid admitted u (tail grid admitted face) (axis grid admitted face) = u face := by
  simp only [outgoing, tail_match grid admitted face, sum_ite_eq', mem_univ, ite_true]

theorem incoming_at_face (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (face : Faces grid) :
    incoming grid admitted u (head grid admitted face) (axis grid admitted face) = u face := by
  simp only [incoming, head_match grid admitted face, sum_ite_eq', mem_univ, ite_true]

theorem outgoing_top_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (cell : Cells grid) (top : cell.val / nx grid % ny grid = ny grid - 1) :
    outgoing grid admitted u cell .Y = 0 := by
  apply sum_eq_zero
  intro face _
  change (if axis grid admitted face = .Y ∧ tail grid admitted face = cell then u face else 0) = 0
  split_ifs with present
  · have row_bound := (decoded_bounds grid admitted face).normal_row present.1
    have same_row := congrArg (fun current : Cells grid => current.val / nx grid % ny grid) present.2
    change (tail grid admitted face).val / nx grid % ny grid < ny grid - 1 at row_bound
    omega
  · rfl

theorem incoming_bottom_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (cell : Cells grid) (bottom : cell.val / nx grid % ny grid = 0) :
    incoming grid admitted u cell .Y = 0 := by
  apply sum_eq_zero
  intro face _
  change (if axis grid admitted face = .Y ∧ head grid admitted face = cell then u face else 0) = 0
  split_ifs with present
  · have row := finite_head_row grid admitted face
    rw [present.1] at row
    simp only [isNormal, ↓reduceIte] at row
    have same_row := congrArg (fun current : Cells grid => current.val / nx grid % ny grid) present.2
    omega
  · rfl

theorem face_component_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (cell : Cells grid) (face : Faces grid) :
    (∑ direction : Fin 3, (c (SourceBridge.axisOf direction) : ℝ) *
      ((if axis grid admitted face = SourceBridge.axisOf direction ∧ tail grid admitted face = cell then u face else 0) -
        (if axis grid admitted face = SourceBridge.axisOf direction ∧ head grid admitted face = cell then u face else 0))) =
      ((if cell = tail grid admitted face then (c (axis grid admitted face) : ℝ) * u face else 0) -
        (if cell = head grid admitted face then (c (axis grid admitted face) : ℝ) * u face else 0)) := by
  cases component_value : axis grid admitted face <;>
    simp [Fin.sum_univ_three, SourceBridge.axisOf_number, eq_comm, mul_sub, mul_ite]

theorem primal_components (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (cell : Cells grid) :
    (FaceTable.model grid admitted c).divergence u cell =
      ∑ direction : Fin 3, (c (SourceBridge.axisOf direction) : ℝ) *
        (outgoing grid admitted u cell (SourceBridge.axisOf direction) - incoming grid admitted u cell (SourceBridge.axisOf direction)) := by
  symm
  calc
    _ = ∑ direction : Fin 3, ∑ face : Faces grid, (c (SourceBridge.axisOf direction) : ℝ) *
        ((if axis grid admitted face = SourceBridge.axisOf direction ∧ tail grid admitted face = cell then u face else 0) -
          (if axis grid admitted face = SourceBridge.axisOf direction ∧ head grid admitted face = cell then u face else 0)) := by
      apply sum_congr rfl
      intro direction _
      rw [outgoing, incoming, ← sum_sub_distrib, mul_sum]
    _ = ∑ face : Faces grid, ∑ direction : Fin 3, (c (SourceBridge.axisOf direction) : ℝ) *
        ((if axis grid admitted face = SourceBridge.axisOf direction ∧ tail grid admitted face = cell then u face else 0) -
          (if axis grid admitted face = SourceBridge.axisOf direction ∧ head grid admitted face = cell then u face else 0)) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro face _
      exact face_component_sum grid admitted c u cell face

theorem nonnormal_false (direction : Axis3) (not_normal : direction ≠ .Y) : isNormal direction = false := by
  cases direction with
  | X => rfl
  | Y => exact False.elim (not_normal rfl)
  | Z => rfl

theorem normal_upper_head (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (normal : axis grid admitted face = .Y)
    (ending : atEnd grid (decoded grid admitted face) true) :
    (head grid admitted face).val / nx grid % ny grid = ny grid - 1 := by
  change (tail grid admitted face).val / nx grid % ny grid + 1 = rowCount grid (axis grid admitted face) at ending
  rw [normal] at ending
  simp only [rowCount, isNormal, ↓reduceIte] at ending
  have row := finite_head_row grid admitted face
  rw [normal] at row
  simp only [isNormal, ↓reduceIte] at row
  omega

theorem closed_upper_rows (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (not_normal : axis grid admitted face ≠ .Y)
    (ending : atEnd grid (decoded grid admitted face) true) :
    (tail grid admitted face).val / nx grid % ny grid = ny grid - 1 ∧
      (head grid admitted face).val / nx grid % ny grid = ny grid - 1 := by
  have normal := nonnormal_false _ not_normal
  change (tail grid admitted face).val / nx grid % ny grid + 1 = rowCount grid (axis grid admitted face) at ending
  simp only [rowCount, normal, Bool.false_eq_true, ↓reduceIte] at ending
  have row := finite_head_row grid admitted face
  simp only [normal, Bool.false_eq_true, ↓reduceIte, add_zero] at row
  omega

theorem closed_lower_rows (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (not_normal : axis grid admitted face ≠ .Y)
    (ending : atEnd grid (decoded grid admitted face) false) :
    (tail grid admitted face).val / nx grid % ny grid = 0 ∧
      (head grid admitted face).val / nx grid % ny grid = 0 := by
  have normal := nonnormal_false _ not_normal
  change (tail grid admitted face).val / nx grid % ny grid = 0 at ending
  have row := finite_head_row grid admitted face
  simp only [normal, Bool.false_eq_true, ↓reduceIte, add_zero] at row
  omega

/-- Positive dual speeds are the two actual outgoing primal samples. The
normal upper cut contributes one stored value; a tangential wall contributes none. -/
theorem positive_speed (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (face : Faces grid) (direction : Axis3) :
    2 * boundaryValue grid (speed grid u) (cutSpeed grid u) (selected grid admitted face direction true) =
      outgoing grid admitted u (tail grid admitted face) direction +
        outgoing grid admitted u (head grid admitted face) direction := by
  cases query : selected grid admitted face direction true with
  | interior minus plus first second =>
    have position := selected_position grid admitted face minus plus first second direction true query
    simp only [↓reduceIte] at position
    subst minus
    have components := selected_components grid admitted face face plus first second direction true query
    have tails := selected_advector_tails grid admitted face face plus first second direction true query
    have first_value : outgoing grid admitted u (tail grid admitted face) direction = u first := by
      calc
        _ = outgoing grid admitted u (tail grid admitted first) (axis grid admitted first) := by rw [tails.1, components.2.2.1]
        _ = _ := outgoing_at_face grid admitted u first
    have second_value : outgoing grid admitted u (head grid admitted face) direction = u second := by
      calc
        _ = outgoing grid admitted u (tail grid admitted second) (axis grid admitted second) := by rw [tails.2, components.2.2.2]
        _ = _ := outgoing_at_face grid admitted u second
    simp only [boundaryValue, interiorValue, cutValue, speed, first_value, second_value]
    ring
  | normalCut tag stored =>
    obtain ⟨_, same_face, same_direction, normal, ending⟩ := selected_cut_meaning grid admitted face stored direction true tag query
    subst stored
    subst direction
    have first_value := outgoing_at_face grid admitted u face
    rw [normal] at first_value
    have second_value := outgoing_top_zero grid admitted u (head grid admitted face)
      (normal_upper_head grid admitted face normal ending)
    simp only [boundaryValue, interiorValue, cutValue, cutSpeed, first_value, second_value]
    ring
  | closedWall tag =>
    obtain ⟨_, same_direction, not_normal, ending⟩ := selected_wall_meaning grid admitted face direction true tag query
    subst direction
    have rows := closed_upper_rows grid admitted face not_normal ending
    have first_value := outgoing_top_zero grid admitted u (tail grid admitted face) rows.1
    have second_value := outgoing_top_zero grid admitted u (head grid admitted face) rows.2
    simp only [boundaryValue, interiorValue, cutValue, first_value, second_value]
    ring

/-- Incoming primal samples use the source-derived commuting square. At the
lower normal cut one sample is the prescribed zero outside the stored carrier. -/
theorem negative_speed (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (face : Faces grid) (direction : Axis3) :
    2 * boundaryValue grid (speed grid u) (cutSpeed grid u) (selected grid admitted face direction false) =
      incoming grid admitted u (tail grid admitted face) direction +
        incoming grid admitted u (head grid admitted face) direction := by
  cases query : selected grid admitted face direction false with
  | interior minus plus first second =>
    have position := selected_position grid admitted face minus plus first second direction false query
    simp only [Bool.false_eq_true, ↓reduceIte] at position
    subst plus
    have components := selected_components grid admitted face minus face first second direction false query
    have heads := selected_advector_heads grid admitted face minus face first second direction false query
    have first_value : incoming grid admitted u (tail grid admitted face) direction = u first := by
      calc
        _ = incoming grid admitted u (head grid admitted first) (axis grid admitted first) := by rw [heads.1, components.2.2.1]
        _ = _ := incoming_at_face grid admitted u first
    have second_value : incoming grid admitted u (head grid admitted face) direction = u second := by
      calc
        _ = incoming grid admitted u (head grid admitted second) (axis grid admitted second) := by rw [heads.2, components.2.2.2]
        _ = _ := incoming_at_face grid admitted u second
    simp only [boundaryValue, interiorValue, cutValue, speed, first_value, second_value]
    ring
  | normalCut tag stored =>
    obtain ⟨_, same_face, same_direction, normal, ending⟩ := selected_cut_meaning grid admitted face stored direction false tag query
    subst stored
    subst direction
    have bottom : (tail grid admitted face).val / nx grid % ny grid = 0 := ending
    have first_value := incoming_bottom_zero grid admitted u (tail grid admitted face) bottom
    have second_value := incoming_at_face grid admitted u face
    rw [normal] at second_value
    simp only [boundaryValue, interiorValue, cutValue, cutSpeed, first_value, second_value]
    ring
  | closedWall tag =>
    obtain ⟨_, same_direction, not_normal, ending⟩ := selected_wall_meaning grid admitted face direction false tag query
    subst direction
    have rows := closed_lower_rows grid admitted face not_normal ending
    have first_value := incoming_bottom_zero grid admitted u (tail grid admitted face) rows.1
    have second_value := incoming_bottom_zero grid admitted u (head grid admitted face) rows.2
    simp only [boundaryValue, interiorValue, cutValue, first_value, second_value]
    ring

/-- Exact inheritance from the actual admitted cell incidence, for every field
and every stored component. Both half-cell normal cuts are retained. -/
theorem dual_divergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) :
    dualDivergence grid admitted c u face =
      ((FaceTable.model grid admitted c).divergence u (tail grid admitted face) +
        (FaceTable.model grid admitted c).divergence u (head grid admitted face)) / 2 := by
  have doubled : 2 * dualDivergence grid admitted c u face =
      (FaceTable.model grid admitted c).divergence u (tail grid admitted face) +
        (FaceTable.model grid admitted c).divergence u (head grid admitted face) := by
    unfold dualDivergence CenteredFlux.gather
    rw [mul_sum, primal_components, primal_components, ← sum_add_distrib]
    apply sum_congr rfl
    intro direction _
    calc
      _ = (c (SourceBridge.axisOf direction) : ℝ) *
          (2 * boundaryValue grid (speed grid u) (cutSpeed grid u) (selected grid admitted face (SourceBridge.axisOf direction) true) -
            2 * boundaryValue grid (speed grid u) (cutSpeed grid u) (selected grid admitted face (SourceBridge.axisOf direction) false)) := by ring
      _ = _ := by rw [positive_speed, negative_speed]; ring
  linarith

theorem dual_divergence_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence u cell = 0) :
    dualDivergence grid admitted c u = 0 := by
  funext face
  rw [dual_divergence, closed, closed]
  norm_num

theorem energy_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    2 * (∑ face, u face * convection grid admitted c u face) =
      ∑ face, u face ^ 2 *
        (((FaceTable.model grid admitted c).divergence u (tail grid admitted face) +
          (FaceTable.model grid admitted c).divergence u (head grid admitted face)) / 2) := by
  simpa only [dual_divergence] using CenteredTransport.energy_work grid admitted c u

end
end Navier.Channel3.CenteredDivergence
