import Navier.Channel3.NeighborInverse
import Navier.Channel3.Viscosity

/-! Exact real gather/scatter correspondence for the actual source neighbor
queries. Both directional queries are source contacts; no native arithmetic,
loop evaluation order, FFT or linear solve is identified by this theorem. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Gather

open FaceTable
noncomputable section
local instance : DecidableEq Axis3 := Classical.decEq _

private theorem backward_exists (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (axis : Axis3) :
    ∃ result : Option (Faces grid), ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) axis false =
      ok (result.map (wordOfFin grid.faces)) := by
  obtain ⟨result, call, bounds⟩ := component_neighbor_total grid admitted (wordOfFin grid.faces face) axis false
  cases result with
  | none => exact ⟨none, call⟩
  | some word =>
    let previous : Faces grid := ⟨word.val, (bounds word rfl).1⟩
    have same : wordOfFin grid.faces previous = word := UScalar.eq_of_val_eq (by simp only [wordOfFin_val]; rfl)
    exact ⟨some previous, by simpa only [Option.map_some, same] using call⟩

def backward (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (axis : Axis3) : Option (Faces grid) :=
  Classical.choose (backward_exists grid admitted face axis)

theorem backward_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (axis : Axis3) :
    ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) axis false =
      ok ((backward grid admitted face axis).map (wordOfFin grid.faces)) :=
  Classical.choose_spec (backward_exists grid admitted face axis)

private theorem map_eq_some (grid : ChannelLayout3) (result : Option (Faces grid)) (face : Faces grid)
    (same : result.map (wordOfFin grid.faces) = some (wordOfFin grid.faces face)) : result = some face := by
  cases result with
  | none => cases same
  | some next =>
    have words := Option.some.inj same
    have values := congrArg UScalar.val words
    have identical : next = face := Fin.ext (by simpa only [wordOfFin_val] using values)
    simp only [identical]

theorem forward_eq_of_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (origin target : Faces grid) (axis : Axis3)
    (source : ChannelLayout3.component_neighbor grid (wordOfFin grid.faces origin) axis true = ok (some (wordOfFin grid.faces target))) :
    Viscosity.neighbor grid admitted origin axis = some target :=
  map_eq_some grid _ target (Result.ok.inj ((Viscosity.neighbor_source grid admitted origin axis).symm.trans source))

theorem backward_eq_of_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (origin target : Faces grid) (axis : Axis3)
    (source : ChannelLayout3.component_neighbor grid (wordOfFin grid.faces origin) axis false = ok (some (wordOfFin grid.faces target))) :
    backward grid admitted origin axis = some target :=
  map_eq_some grid _ target (Result.ok.inj ((backward_source grid admitted origin axis).symm.trans source))

/-- Exact partial inverse relation between independently selected source queries. -/
theorem forward_iff_backward (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (origin target : Faces grid) (axis : Axis3) :
    Viscosity.neighbor grid admitted origin axis = some target ↔ backward grid admitted target axis = some origin := by
  constructor
  · intro forward
    have first := Viscosity.neighbor_source grid admitted origin axis
    rw [forward, Option.map_some] at first
    have reversed := NeighborGeometry.neighbor_reverse grid admitted (wordOfFin grid.faces origin)
      (wordOfFin grid.faces target) axis true (by simpa only [wordOfFin_val] using origin.isLt) first
    simp only [Bool.not_true] at reversed
    have mapped := Result.ok.inj ((backward_source grid admitted target axis).symm.trans reversed)
    exact map_eq_some grid _ origin mapped
  · intro back
    have first := backward_source grid admitted target axis
    rw [back, Option.map_some] at first
    have reversed := NeighborGeometry.neighbor_reverse grid admitted (wordOfFin grid.faces target)
      (wordOfFin grid.faces origin) axis false (by simpa only [wordOfFin_val] using target.isLt) first
    simp only [Bool.not_false] at reversed
    have mapped := Result.ok.inj ((Viscosity.neighbor_source grid admitted origin axis).symm.trans reversed)
    exact map_eq_some grid _ target mapped

def jump (grid : ChannelLayout3) (u : Faces grid → ℝ) (face : Faces grid) : Option (Faces grid) → ℝ
  | none => 0 | some next => u next - u face

/-- The real interpretation of the native two-query row, with separate walls. -/
def gather (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) (face : Faces grid) : ℝ :=
  (∑ direction : Fin 3, (rate (SourceBridge.axisOf direction) : ℝ) *
    (jump grid u face (Viscosity.neighbor grid admitted face (SourceBridge.axisOf direction)) +
      jump grid u face (backward grid admitted face (SourceBridge.axisOf direction)))) -
    ((Viscosity.wallRate grid admitted rate face true : ℝ) +
      (Viscosity.wallRate grid admitted rate face false : ℝ)) * u face

private theorem edge_contribution (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) (link : Viscosity.Links grid) :
    ((if face = Viscosity.tail grid link then (Viscosity.linkRate grid admitted rate link : ℝ) *
        (u (Viscosity.head grid admitted link) - u (Viscosity.tail grid link)) else 0) -
      (if face = Viscosity.head grid admitted link then (Viscosity.linkRate grid admitted rate link : ℝ) *
        (u (Viscosity.head grid admitted link) - u (Viscosity.tail grid link)) else 0)) =
      (rate (Viscosity.direction grid link) : ℝ) *
        ((if face = Viscosity.tail grid link then jump grid u (Viscosity.tail grid link)
          (Viscosity.neighbor grid admitted (Viscosity.tail grid link) (Viscosity.direction grid link)) else 0) -
        (if Viscosity.neighbor grid admitted (Viscosity.tail grid link) (Viscosity.direction grid link) = some face then
          u face - u (Viscosity.tail grid link) else 0)) := by
  cases query : Viscosity.neighbor grid admitted (Viscosity.tail grid link) (Viscosity.direction grid link) with
  | none => simp only [Viscosity.head, Viscosity.linkRate, query, Option.getD_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, NNReal.coe_zero, ite_self, sub_self, jump, reduceCtorEq, mul_zero]
  | some next =>
    simp only [Viscosity.head, Viscosity.linkRate, query, Option.getD_some, Option.isSome_some,
      ↓reduceIte, jump, Option.some.injEq]
    by_cases same : face = next
    · subst face
      simp only [↓reduceIte, mul_sub, mul_ite, mul_zero]
    · have different : next ≠ face := Ne.symm same
      simp only [same, different, ↓reduceIte, sub_zero, mul_ite, mul_zero]

private theorem wall_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) :
    (∑ w : Viscosity.Walls grid, if face = (Viscosity.wallEquivalence grid w).2 then
      (Viscosity.wallRate grid admitted rate (Viscosity.wallEquivalence grid w).2
        (decide ((Viscosity.wallEquivalence grid w).1 = 0)) : ℝ) * u (Viscosity.wallEquivalence grid w).2 else 0) =
      ((Viscosity.wallRate grid admitted rate face true : ℝ) +
        (Viscosity.wallRate grid admitted rate face false : ℝ)) * u face := by
  rw [Fintype.sum_equiv (Viscosity.wallEquivalence grid) _
    (fun entry => if face = entry.2 then (Viscosity.wallRate grid admitted rate entry.2 (decide (entry.1 = 0)) : ℝ) * u entry.2 else 0)
    (by intro w; rfl), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, decide_true, one_ne_zero, decide_false,
    sum_ite_eq, mem_univ, ite_true]
  ring

private theorem rhs_edges (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) :
    (Viscosity.model grid admitted rate).rhs u face =
      (∑ direction : Fin 3, ∑ origin : Faces grid, (rate (SourceBridge.axisOf direction) : ℝ) *
        ((if face = origin then jump grid u origin (Viscosity.neighbor grid admitted origin (SourceBridge.axisOf direction)) else 0) -
        (if Viscosity.neighbor grid admitted origin (SourceBridge.axisOf direction) = some face then u face - u origin else 0))) -
      ((Viscosity.wallRate grid admitted rate face true : ℝ) + (Viscosity.wallRate grid admitted rate face false : ℝ)) * u face := by
  change (∑ link : Viscosity.Links grid, _) - _ = _
  simp only [Viscosity.model]
  rw [wall_sum]
  congr 1
  rw [Fintype.sum_equiv (Viscosity.linkEquivalence grid) _
    (fun entry => (rate (SourceBridge.axisOf entry.1) : ℝ) *
      ((if face = entry.2 then jump grid u entry.2 (Viscosity.neighbor grid admitted entry.2 (SourceBridge.axisOf entry.1)) else 0) -
        (if Viscosity.neighbor grid admitted entry.2 (SourceBridge.axisOf entry.1) = some face then u face - u entry.2 else 0)))
    (by intro link; exact edge_contribution grid admitted rate u face link), Fintype.sum_prod_type]

private theorem incoming_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (face : Faces grid) (axis : Axis3) :
    (∑ origin, if Viscosity.neighbor grid admitted origin axis = some face then u face - u origin else 0) =
      -jump grid u face (backward grid admitted face axis) := by
  simp_rw [forward_iff_backward grid admitted _ face axis]
  cases query : backward grid admitted face axis with
  | none => simp only [reduceCtorEq, ↓reduceIte, sum_const_zero, jump, neg_zero]
  | some previous =>
    simp only [Option.some.injEq, sum_ite_eq, mem_univ, ite_true, jump]
    ring

/-- Exact gather = forward scatter, on every admitted source layout, including
ny=1 and ny=2. No symmetry or final energy identity is assumed. -/
theorem gather_eq_scatter (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) :
    gather grid admitted rate u face = (Viscosity.model grid admitted rate).rhs u face := by
  rw [rhs_edges]
  unfold gather
  congr 1
  apply sum_congr rfl
  intro direction _
  rw [← mul_sum, sum_sub_distrib, incoming_sum]
  simp only [sum_ite_eq, mem_univ, ite_true, sub_neg_eq_add]

/-- The source-query gather inherits the separately tagged physical loss. -/
theorem work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    ∑ face, u face * gather grid admitted rate u face = -(Viscosity.model grid admitted rate).dissipation u := by
  simp_rw [gather_eq_scatter]
  exact Viscosity.work grid admitted rate u

theorem momentum_component (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Axis3) :
    (∑ face, if FaceTable.axis grid admitted face = component then gather grid admitted rate u face else 0) =
      -(Viscosity.wallComponentMomentum grid admitted rate u component true +
        Viscosity.wallComponentMomentum grid admitted rate u component false) := by
  classical
  simp_rw [gather_eq_scatter]
  exact Viscosity.momentum_component grid admitted rate u component

end
end Navier.Channel3.Gather
