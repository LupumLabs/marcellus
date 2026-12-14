import Navier.Channel3.Neighbors
import Navier.Semantics.TransientStokes

/-! Source-selected compact channel viscosity. Each positive source neighbor
query occupies one link slot; an absent query is represented explicitly by a
zero-rate self link. Two separately tagged wall slots remain for every face.
Rates are exact nonnegative inputs, independent of inverse spacing. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Navier.Channel3.Viscosity

noncomputable section
local instance : DecidableEq Axis3 := Classical.decEq _
open FaceTable

private theorem finite_neighbor_exists (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) :
    ∃ result : Option (Faces grid), ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) direction true =
      ok (result.map (wordOfFin grid.faces)) := by
  obtain ⟨result, call, bounds⟩ := component_neighbor_total grid admitted (wordOfFin grid.faces face) direction true
  cases result with
  | none => exact ⟨none, call⟩
  | some word =>
    let next : Faces grid := ⟨word.val, (bounds word rfl).1⟩
    have same : wordOfFin grid.faces next = word := UScalar.eq_of_val_eq (by simp only [wordOfFin_val]; rfl)
    exact ⟨some next, by simpa only [Option.map_some, same] using call⟩

def neighbor (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) : Option (Faces grid) :=
  Classical.choose (finite_neighbor_exists grid admitted face direction)

theorem neighbor_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) :
    ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) direction true =
      ok ((neighbor grid admitted face direction).map (wordOfFin grid.faces)) :=
  Classical.choose_spec (finite_neighbor_exists grid admitted face direction)

theorem neighbor_component (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face next : Faces grid) (direction : Axis3)
    (present : neighbor grid admitted face direction = some next) :
    FaceTable.axis grid admitted next = FaceTable.axis grid admitted face := by
  obtain ⟨result, call, bounds⟩ := component_neighbor_total grid admitted (wordOfFin grid.faces face) direction true
  have next_call : ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) direction true =
      ok (some (wordOfFin grid.faces next)) := by
    simpa only [present, Option.map_some] using neighbor_source grid admitted face direction
  have same : result = some (wordOfFin grid.faces next) := Result.ok.inj (call.symm.trans next_call)
  obtain ⟨_, first, second, first_call, second_call, components⟩ := bounds _ same
  rw [← decoded_eq_of_source grid admitted face first first_call,
    ← decoded_eq_of_source grid admitted next second second_call] at components
  exact components

abbrev Links (grid : ChannelLayout3) := Fin (3 * grid.faces.val)
abbrev Walls (grid : ChannelLayout3) := Fin (2 * grid.faces.val)

def linkEquivalence (grid : ChannelLayout3) : Links grid ≃ Fin 3 × Faces grid := finProdFinEquiv.symm
def wallEquivalence (grid : ChannelLayout3) : Walls grid ≃ Fin 2 × Faces grid := finProdFinEquiv.symm

def direction (grid : ChannelLayout3) (link : Links grid) : Axis3 := SourceBridge.axisOf (linkEquivalence grid link).1

def tail (grid : ChannelLayout3) (link : Links grid) : Faces grid := (linkEquivalence grid link).2

def head (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (link : Links grid) : Faces grid :=
  (neighbor grid admitted (tail grid link) (direction grid link)).getD (tail grid link)

def linkRate (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (link : Links grid) : ℝ≥0 :=
  if (neighbor grid admitted (tail grid link) (direction grid link)).isSome then rate (direction grid link) else 0

def wallOption (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (lower : Bool) : Option WallCoefficient3 :=
  wallFormula grid (decoded grid admitted face) lower

theorem wallOption_description (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (lower : Bool) :
    wallOption grid admitted face lower =
      if (if lower then tailAt grid face.val / nx grid % ny grid = 0
        else tailAt grid face.val / nx grid % ny grid + 1 = rowCount grid (componentAt grid face.val)) then
        some (if isNormal (componentAt grid face.val) then WallCoefficient3.One else WallCoefficient3.Two) else none := by
  change (if (if lower then (FaceTable.tail grid admitted face).val / nx grid % ny grid = 0
      else (FaceTable.tail grid admitted face).val / nx grid % ny grid + 1 = rowCount grid (FaceTable.axis grid admitted face)) then
      some (if isNormal (FaceTable.axis grid admitted face) then WallCoefficient3.One else WallCoefficient3.Two) else none) = _
  rw [(block_description grid admitted face).1, (block_description grid admitted face).2]

def wallMultiplier : Option WallCoefficient3 → ℝ≥0
  | none => 0 | some .One => 1 | some .Two => 2

def wallRate (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (face : Faces grid) (lower : Bool) : ℝ≥0 :=
  wallMultiplier (wallOption grid admitted face lower) * rate .Y

def model (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0) :
    Semantics.ChannelViscosity.Model grid.faces.val (3 * grid.faces.val) (2 * grid.faces.val) where
  tail := tail grid
  head := head grid admitted
  rate := linkRate grid admitted rate
  wallNode := fun w => (wallEquivalence grid w).2
  wallRate := fun w => wallRate grid admitted rate (wallEquivalence grid w).2 (decide ((wallEquivalence grid w).1 = 0))

/-- Absent source neighbors contribute no flux or work. -/
theorem absent_link (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (link : Links grid) (absent : neighbor grid admitted (tail grid link) (direction grid link) = none) :
    ChannelLayout3.component_neighbor grid (wordOfFin grid.faces (tail grid link)) (direction grid link) true = ok none ∧
      head grid admitted link = tail grid link ∧ linkRate grid admitted rate link = 0 := by
  exact ⟨by simpa only [absent, Option.map_none] using neighbor_source grid admitted (tail grid link) (direction grid link),
    by simp only [head, absent, Option.getD_none], by simp only [linkRate, absent, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]⟩

theorem present_link (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (link : Links grid) (next : Faces grid)
    (present : neighbor grid admitted (tail grid link) (direction grid link) = some next) :
    ChannelLayout3.component_neighbor grid (wordOfFin grid.faces (tail grid link)) (direction grid link) true =
        ok (some (wordOfFin grid.faces next)) ∧
      head grid admitted link = next ∧ linkRate grid admitted rate link = rate (direction grid link) := by
  exact ⟨by simpa only [present, Option.map_some] using neighbor_source grid admitted (tail grid link) (direction grid link),
    by simp only [head, present, Option.getD_some], by simp only [linkRate, present, Option.isSome_some, ↓reduceIte]⟩

theorem endpoint_components (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (link : Links grid) :
    FaceTable.axis grid admitted (head grid admitted link) = FaceTable.axis grid admitted (tail grid link) := by
  cases same : neighbor grid admitted (tail grid link) (direction grid link) with
  | none => simp only [head, same, Option.getD_none]
  | some next =>
    simpa only [head, same, Option.getD_some] using neighbor_component grid admitted (tail grid link) next (direction grid link) same

theorem wall_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (lower : Bool) :
    ChannelLayout3.wall grid (wordOfFin grid.faces face) lower = ok (wallOption grid admitted face lower) :=
  wall_spec grid admitted face lower

def wallDissipation (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) (lower : Bool) : ℝ :=
  ∑ face, (wallRate grid admitted rate face lower : ℝ) * u face ^ 2

def wallMomentum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) (lower : Bool) : ℝ :=
  ∑ face, (wallRate grid admitted rate face lower : ℝ) * u face

private theorem wall_sum (grid : ChannelLayout3) (f : Faces grid → Bool → ℝ) :
    (∑ w : Walls grid, f (wallEquivalence grid w).2 (decide ((wallEquivalence grid w).1 = 0))) =
      (∑ face, f face true) + ∑ face, f face false := by
  rw [Fintype.sum_equiv (wallEquivalence grid) _ (fun entry => f entry.2 (decide (entry.1 = 0))) (by intro w; rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, decide_true, one_ne_zero, decide_false]

theorem dissipation_split (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) :
    (model grid admitted rate).dissipation u = (model grid admitted rate).interiorDissipation u +
      wallDissipation grid admitted rate u true + wallDissipation grid admitted rate u false := by
  rw [Semantics.ChannelViscosity.Model.dissipation]
  change _ + (∑ w : Walls grid, (wallRate grid admitted rate (wallEquivalence grid w).2
    (decide ((wallEquivalence grid w).1 = 0)) : ℝ) * u (wallEquivalence grid w).2 ^ 2) = _
  rw [wall_sum grid (fun face lower => (wallRate grid admitted rate face lower : ℝ) * u face ^ 2)]
  simp only [wallDissipation]
  ring

theorem work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) :
    ∑ face, u face * (model grid admitted rate).rhs u face = -(model grid admitted rate).dissipation u :=
  (model grid admitted rate).work u

theorem momentum_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) :
    ∑ face, (model grid admitted rate).rhs u face =
      -(wallMomentum grid admitted rate u true + wallMomentum grid admitted rate u false) := by
  have balance := (model grid admitted rate).momentum u
  change _ = -(∑ w : Walls grid, (wallRate grid admitted rate (wallEquivalence grid w).2
    (decide ((wallEquivalence grid w).1 = 0)) : ℝ) * u (wallEquivalence grid w).2) at balance
  rw [wall_sum grid (fun face lower => (wallRate grid admitted rate face lower : ℝ) * u face)] at balance
  exact balance

theorem dissipation_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) : 0 ≤ (model grid admitted rate).dissipation u :=
  (model grid admitted rate).dissipation_nonnegative u

theorem constant_interior_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (value : ℝ) : (model grid admitted rate).interiorDissipation (fun _ => value) = 0 := by
  simp only [Semantics.ChannelViscosity.Model.interiorDissipation, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero]

/-- Componentwise constants have no interior jump, but still feel no-slip walls. -/
def constant (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (values : Axis3 → ℝ) : Faces grid → ℝ :=
  fun face => values (FaceTable.axis grid admitted face)

theorem constant_jump_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (values : Axis3 → ℝ) (link : Links grid) :
    constant grid admitted values (head grid admitted link) - constant grid admitted values (tail grid link) = 0 := by
  simp only [constant, endpoint_components, sub_self]

theorem component_constant_interior_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (values : Axis3 → ℝ) :
    (model grid admitted rate).interiorDissipation (constant grid admitted values) = 0 := by
  change (∑ link, (linkRate grid admitted rate link : ℝ) *
    (constant grid admitted values (head grid admitted link) - constant grid admitted values (tail grid link)) ^ 2) = 0
  simp only [constant_jump_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero]

theorem component_constant_rhs (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (values : Axis3 → ℝ) (face : Faces grid) :
    (model grid admitted rate).rhs (constant grid admitted values) face =
      -((wallRate grid admitted rate face true : ℝ) + (wallRate grid admitted rate face false : ℝ)) *
        constant grid admitted values face := by
  change (∑ link, ((if face = tail grid link then (linkRate grid admitted rate link : ℝ) *
      (constant grid admitted values (head grid admitted link) - constant grid admitted values (tail grid link)) else 0) -
    (if face = head grid admitted link then (linkRate grid admitted rate link : ℝ) *
      (constant grid admitted values (head grid admitted link) - constant grid admitted values (tail grid link)) else 0))) -
      (∑ w : Walls grid, if face = (wallEquivalence grid w).2 then
        (wallRate grid admitted rate (wallEquivalence grid w).2 (decide ((wallEquivalence grid w).1 = 0)) : ℝ) *
          constant grid admitted values (wallEquivalence grid w).2 else 0) = _
  simp only [constant_jump_zero, mul_zero, ite_self, sub_self, sum_const_zero, zero_sub]
  rw [wall_sum grid (fun node lower => if face = node then
    (wallRate grid admitted rate node lower : ℝ) * constant grid admitted values node else 0)]
  simp only [sum_ite_eq, mem_univ, ite_true]
  ring

def wallComponentMomentum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) (component : Axis3) (lower : Bool) : ℝ :=
  ∑ face, if FaceTable.axis grid admitted face = component then
    (wallRate grid admitted rate face lower : ℝ) * u face else 0

/-- Interior exchange cancels separately in each actual source component.
Stationary walls supply the remaining signed impulse. -/
theorem momentum_component (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Axis3) :
    (∑ face, if FaceTable.axis grid admitted face = component then (model grid admitted rate).rhs u face else 0) =
      -(wallComponentMomentum grid admitted rate u component true + wallComponentMomentum grid admitted rate u component false) := by
  let indicator : Faces grid → ℝ := fun face => if FaceTable.axis grid admitted face = component then 1 else 0
  have jump : ∀ link, indicator (head grid admitted link) - indicator (tail grid link) = 0 := by
    intro link
    simp only [indicator, endpoint_components, sub_self]
  have balance := Semantics.TransientStokes.viscous_pairing (model grid admitted rate) indicator u
  change (∑ face, indicator face * (model grid admitted rate).rhs u face) =
    -(∑ link, (linkRate grid admitted rate link : ℝ) * (indicator (head grid admitted link) - indicator (tail grid link)) *
      (u (head grid admitted link) - u (tail grid link))) -
    ∑ w : Walls grid, (wallRate grid admitted rate (wallEquivalence grid w).2 (decide ((wallEquivalence grid w).1 = 0)) : ℝ) *
      indicator (wallEquivalence grid w).2 * u (wallEquivalence grid w).2 at balance
  simp only [jump, mul_zero, zero_mul, sum_const_zero, neg_zero, zero_sub] at balance
  rw [wall_sum grid (fun face lower => (wallRate grid admitted rate face lower : ℝ) * indicator face * u face)] at balance
  simpa only [indicator, wallComponentMomentum, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero] using balance

end
end Navier.Channel3.Viscosity
