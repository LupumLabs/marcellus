import Navier.Channel3.CenteredCoordinates
import Navier.Channel3.CenteredStokes
import Navier.Channel3.SourceRegressions

/-! Exact rational evaluation used by the finite regressions. Every executable
coordinate expression is related below to the actual source-backed model. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredRegressionEvaluation

open FaceTable CenteredSelectors CenteredCoordinates CenteredIncidence CenteredFlux CenteredTransport

def lift (grid : ChannelLayout3) (u : Nat → ℚ) : Faces grid → ℝ := fun face => u face.val

def fluxValue (u : Nat → ℚ) : Datum → ℚ
  | .interior minus plus first second => (u first + u second) / 2 * ((u minus + u plus) / 2)
  | .normalCut _ face => u face ^ 2 / 4
  | .closedWall _ => 0

def speedValue (u : Nat → ℚ) : Datum → ℚ
  | .interior _minus _plus first second => (u first + u second) / 2
  | .normalCut _ face => u face / 2
  | .closedWall _ => 0

def qConvection (grid : ChannelLayout3) (c : Axis3 → ℚ) (u : Nat → ℚ) (face : Nat) : ℚ :=
  ∑ direction : Fin 3, c (SourceBridge.axisOf direction) *
    (fluxValue u (description grid face (SourceBridge.axisOf direction) true) -
      fluxValue u (description grid face (SourceBridge.axisOf direction) false))

def qDual (grid : ChannelLayout3) (c : Axis3 → ℚ) (u : Nat → ℚ) (face : Nat) : ℚ :=
  ∑ direction : Fin 3, c (SourceBridge.axisOf direction) *
    (speedValue u (description grid face (SourceBridge.axisOf direction) true) -
      speedValue u (description grid face (SourceBridge.axisOf direction) false))

theorem flux_value_cast (grid : ChannelLayout3) (u : Nat → ℚ) (boundary : Boundary grid) :
    boundaryValue grid (flux grid (lift grid u)) (cutFlux grid (lift grid u)) boundary =
      (fluxValue u (datum grid boundary) : ℝ) := by
  cases boundary <;> simp [boundaryValue, interiorValue, cutValue, flux, cutFlux, lift, datum, fluxValue]

theorem speed_value_cast (grid : ChannelLayout3) (u : Nat → ℚ) (boundary : Boundary grid) :
    boundaryValue grid (speed grid (lift grid u)) (cutSpeed grid (lift grid u)) boundary =
      (speedValue u (datum grid boundary) : ℝ) := by
  cases boundary <;> simp [boundaryValue, interiorValue, cutValue, speed, cutSpeed, lift, datum, speedValue]

theorem convection_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (u : Nat → ℚ) (face : Faces grid) :
    convection grid admitted c (lift grid u) face = (qConvection grid coefficients u face.val : ℝ) := by
  simp only [convection, gather, flux_value_cast, selected_description, qConvection,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, same]

theorem dual_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (u : Nat → ℚ) (face : Faces grid) :
    dualDivergence grid admitted c (lift grid u) face = (qDual grid coefficients u face.val : ℝ) := by
  simp only [dualDivergence, gather, speed_value_cast, selected_description, qDual,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, same]

def headAt (grid : ChannelLayout3) (face : Nat) : Nat :=
  encodePoint grid (advance grid (componentAt grid face) (pointAt grid (tailAt grid face)))

theorem head_description (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    (head grid admitted face).val = headAt grid face.val := by
  have encoded := congrArg (encodePoint grid) (finite_head_point grid admitted face)
  rw [encode_pointAt, (block_description grid admitted face).1, (block_description grid admitted face).2] at encoded
  exact encoded

def qDivergence (grid : ChannelLayout3) (c : Axis3 → ℚ) (u : Nat → ℚ) (cell : Nat) : ℚ :=
  ∑ face ∈ range grid.faces.val,
    ((if cell = tailAt grid face then c (componentAt grid face) * u face else 0) -
      (if cell = headAt grid face then c (componentAt grid face) * u face else 0))

theorem divergence_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (u : Nat → ℚ) (cell : Cells grid) :
    (FaceTable.model grid admitted c).divergence (lift grid u) cell =
      (qDivergence grid coefficients u cell.val : ℝ) := by
  classical
  change (∑ face : Faces grid, _) = _
  rw [qDivergence, ← Fin.sum_univ_eq_sum_range, Rat.cast_sum]
  apply sum_congr rfl
  intro face _
  have blocks := block_description grid admitted face
  simp only [FaceTable.model, lift, blocks.1, Rat.cast_sub, same]
  have tails : cell = tail grid admitted face ↔ cell.val = tailAt grid face.val := by
    rw [← blocks.2, Fin.ext_iff]
  have heads : cell = head grid admitted face ↔ cell.val = headAt grid face.val := by
    rw [← head_description grid admitted face, Fin.ext_iff]
  simp only [tails, heads, apply_ite, Rat.cast_mul, Rat.cast_zero]
  split_ifs <;> rfl

def qWork (grid : ChannelLayout3) (u value : Nat → ℚ) : ℚ := ∑ face ∈ range grid.faces.val, u face * value face

theorem work_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (u : Nat → ℚ) :
    (∑ face, lift grid u face * convection grid admitted c (lift grid u) face) =
      (qWork grid u (qConvection grid coefficients u) : ℝ) := by
  rw [qWork, ← Fin.sum_univ_eq_sum_range]
  simp only [Rat.cast_sum, Rat.cast_mul, lift, convection_cast grid admitted c coefficients same u]

def jumpValue (u : Nat → ℚ) (forward : Bool) : Datum → ℚ
  | .interior minus plus _ _ => if forward then u plus - u minus else u minus - u plus
  | _ => 0

theorem forward_jump_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Nat → ℚ) (face : Faces grid) (direction : Axis3) :
    Gather.jump grid (lift grid u) face (Viscosity.neighbor grid admitted face direction) =
      (jumpValue u true (description grid face.val direction true) : ℝ) := by
  rw [← selected_description grid admitted face direction true]
  cases chosen : selected grid admitted face direction true with
  | interior minus plus first second =>
    have position := selected_position grid admitted face minus plus first second direction true chosen
    simp only [↓reduceIte] at position
    have meaning := selected_interior_meaning grid admitted face minus plus first second direction true chosen
    have next := Gather.forward_eq_of_source grid admitted minus plus direction meaning.positive_neighbor
    rw [position, next]
    simp only [Gather.jump, lift, datum, jumpValue, ↓reduceIte, Rat.cast_sub]
  | normalCut tag stored =>
    cases next : Viscosity.neighbor grid admitted face direction with
    | none => norm_num [Gather.jump, jumpValue, datum]
    | some target =>
      have called := Viscosity.neighbor_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction true called
      rw [chosen] at impossible
      cases impossible
  | closedWall tag =>
    cases next : Viscosity.neighbor grid admitted face direction with
    | none => norm_num [Gather.jump, jumpValue, datum]
    | some target =>
      have called := Viscosity.neighbor_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction true called
      rw [chosen] at impossible
      cases impossible

theorem backward_jump_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Nat → ℚ) (face : Faces grid) (direction : Axis3) :
    Gather.jump grid (lift grid u) face (Gather.backward grid admitted face direction) =
      (jumpValue u false (description grid face.val direction false) : ℝ) := by
  rw [← selected_description grid admitted face direction false]
  cases chosen : selected grid admitted face direction false with
  | interior minus plus first second =>
    have position := selected_position grid admitted face minus plus first second direction false chosen
    simp only [Bool.false_eq_true, ↓reduceIte] at position
    have meaning := selected_interior_meaning grid admitted face minus plus first second direction false chosen
    have called : ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) direction false =
        ok (some (wordOfFin grid.faces minus)) := by simpa only [Bool.false_eq_true, ↓reduceIte] using meaning.input_neighbor
    have next := Gather.backward_eq_of_source grid admitted face minus direction called
    rw [next, position]
    simp only [Gather.jump, lift, datum, jumpValue, Bool.false_eq_true, ↓reduceIte, Rat.cast_sub]
  | normalCut tag stored =>
    cases next : Gather.backward grid admitted face direction with
    | none => norm_num [Gather.jump, jumpValue, datum]
    | some target =>
      have called := Gather.backward_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction false called
      rw [chosen] at impossible
      cases impossible
  | closedWall tag =>
    cases next : Gather.backward grid admitted face direction with
    | none => norm_num [Gather.jump, jumpValue, datum]
    | some target =>
      have called := Gather.backward_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction false called
      rw [chosen] at impossible
      cases impossible

def wallNumber (grid : ChannelLayout3) (face : Nat) (lower : Bool) : ℚ :=
  if terminal grid (componentAt grid face) .Y (!lower) (pointAt grid (tailAt grid face)) then
    if isNormal (componentAt grid face) then 1 else 2
  else 0

theorem wall_rate_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (rate axis : ℝ) = (coefficients axis : ℝ))
    (face : Faces grid) (lower : Bool) :
    (Viscosity.wallRate grid admitted rate face lower : ℝ) =
      (wallNumber grid face.val lower * coefficients .Y : ℚ) := by
  simp only [Viscosity.wallRate, Viscosity.wallOption_description, wallNumber, terminal,
    pointAt, isNormal, true_and, NNReal.coe_mul, same, Rat.cast_mul]
  cases lower <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals split_ifs <;> norm_num [Viscosity.wallMultiplier]

def qViscous (grid : ChannelLayout3) (rate : Axis3 → ℚ) (u : Nat → ℚ) (face : Nat) : ℚ :=
  (∑ direction : Fin 3, rate (SourceBridge.axisOf direction) *
    (jumpValue u true (description grid face (SourceBridge.axisOf direction) true) +
      jumpValue u false (description grid face (SourceBridge.axisOf direction) false))) -
    (wallNumber grid face true * rate .Y + wallNumber grid face false * rate .Y) * u face

theorem viscous_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (rate axis : ℝ) = (coefficients axis : ℝ))
    (u : Nat → ℚ) (face : Faces grid) :
    Gather.gather grid admitted rate (lift grid u) face = (qViscous grid coefficients u face.val : ℝ) := by
  simp only [Gather.gather, qViscous, forward_jump_cast, backward_jump_cast, wall_rate_cast grid admitted rate coefficients same,
    lift, Rat.cast_sub, Rat.cast_sum, Rat.cast_add, Rat.cast_mul, same]

def cutValueNumber (u : Nat → ℚ) : Datum → ℚ
  | .normalCut _ face => u face ^ 2 / 4
  | _ => 0

def qCutTrace (grid : ChannelLayout3) (u : Nat → ℚ) (forward : Bool) : ℚ :=
  ∑ face ∈ range grid.faces.val, cutValueNumber u (description grid face .Y forward)

theorem cut_trace_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Nat → ℚ) (tag : NavierGrid3Source.cartesian.channel3.advection_layout.ChannelSide3) :
    CenteredMomentum.cutTrace grid admitted (lift grid u) tag =
      (qCutTrace grid u (CenteredMomentum.forward tag) : ℝ) := by
  have value (boundary : Boundary grid) :
      cutValue grid (cutFlux grid (lift grid u)) boundary = (cutValueNumber u (datum grid boundary) : ℝ) := by
    cases boundary <;> simp [cutValue, cutFlux, lift, datum, cutValueNumber]
  rw [CenteredMomentum.cut_trace_eq, qCutTrace, ← Fin.sum_univ_eq_sum_range]
  simp only [value, selected_description, Rat.cast_sum]

def componentNumber : Axis3 → Nat | .X => 0 | .Y => 1 | .Z => 2

theorem component_number_iff (first second : Axis3) : first = second ↔ componentNumber first = componentNumber second := by
  cases first <;> cases second <;> simp [componentNumber]

def qComponent (grid : ChannelLayout3) (value : Nat → ℚ) (component : Axis3) : ℚ :=
  ∑ face ∈ range grid.faces.val,
    if componentNumber (componentAt grid face) = componentNumber component then value face else 0

theorem component_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (u : Nat → ℚ) (component : Axis3) :
    CenteredMomentum.componentSum grid admitted (convection grid admitted c (lift grid u)) component =
      (qComponent grid (qConvection grid coefficients u) component : ℝ) := by
  classical
  rw [CenteredMomentum.componentSum, qComponent, ← Fin.sum_univ_eq_sum_range, Rat.cast_sum]
  apply sum_congr rfl
  intro face _
  simp only [(block_description grid admitted face).1, component_number_iff, convection_cast grid admitted c coefficients same]
  split_ifs <;> simp only [Rat.cast_zero]

end Navier.Channel3.CenteredRegressionEvaluation
