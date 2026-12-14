import Navier.Channel3.CenteredBoundary
import Navier.Channel3.Gather

/-! Shared oriented transfers and independently queried rows on the actual
compact source carrier. Interior/cut kernels are separate; walls carry zero. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (ChannelSide3)
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredFlux

open FaceTable CenteredSelectors
noncomputable section

abbrev InteriorKernel (grid : ChannelLayout3) := Faces grid → Faces grid → Faces grid → Faces grid → ℝ
abbrev CutKernel (grid : ChannelLayout3) := Faces grid → ℝ

def interiorValue (grid : ChannelLayout3) (kernel : InteriorKernel grid) : Boundary grid → ℝ
  | .interior minus plus first second => kernel minus plus first second
  | _ => 0

def cutValue (grid : ChannelLayout3) (kernel : CutKernel grid) : Boundary grid → ℝ
  | .normalCut _ face => kernel face
  | _ => 0

def boundaryValue (grid : ChannelLayout3) (interior : InteriorKernel grid) (cut : CutKernel grid)
    (boundary : Boundary grid) : ℝ := interiorValue grid interior boundary + cutValue grid cut boundary

def interiorContribution (grid : ChannelLayout3) (kernel : InteriorKernel grid) (face : Faces grid) : Boundary grid → ℝ
  | .interior minus plus first second =>
      (if face = minus then kernel minus plus first second else 0) -
      (if face = plus then kernel minus plus first second else 0)
  | _ => 0

def cutContribution (grid : ChannelLayout3) (kernel : CutKernel grid) (face : Faces grid) : Boundary grid → ℝ
  | .normalCut _ stored => if face = stored then kernel stored else 0
  | _ => 0

def gather (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (interior : InteriorKernel grid) (cut : CutKernel grid) (face : Faces grid) : ℝ :=
  ∑ direction : Fin 3, (c (SourceBridge.axisOf direction) : ℝ) *
    (boundaryValue grid interior cut (selected grid admitted face (SourceBridge.axisOf direction) true) -
      boundaryValue grid interior cut (selected grid admitted face (SourceBridge.axisOf direction) false))

def scatter (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (interior : InteriorKernel grid) (cut : CutKernel grid) (face : Faces grid) : ℝ :=
  (∑ direction : Fin 3, ∑ origin : Faces grid, (c (SourceBridge.axisOf direction) : ℝ) *
    interiorContribution grid interior face (selected grid admitted origin (SourceBridge.axisOf direction) true)) +
  (c .Y : ℝ) * (∑ origin, cutContribution grid cut face (selected grid admitted origin .Y true)) -
  (c .Y : ℝ) * (∑ origin, cutContribution grid cut face (selected grid admitted origin .Y false))

theorem cut_value_horizontal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (cut : CutKernel grid) (face : Faces grid) (direction : Axis3) (forward : Bool)
    (horizontal : direction ≠ .Y) : cutValue grid cut (selected grid admitted face direction forward) = 0 := by
  cases query : selected grid admitted face direction forward with
  | interior minus plus first second => rfl
  | normalCut tag stored =>
    exact False.elim (horizontal (selected_cut_meaning grid admitted face stored direction forward tag query).2.2.1)
  | closedWall tag => rfl

theorem gather_parts (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (interior : InteriorKernel grid) (cut : CutKernel grid) (face : Faces grid) :
    gather grid admitted c interior cut face =
      (∑ direction : Fin 3, (c (SourceBridge.axisOf direction) : ℝ) *
        (interiorValue grid interior (selected grid admitted face (SourceBridge.axisOf direction) true) -
          interiorValue grid interior (selected grid admitted face (SourceBridge.axisOf direction) false))) +
      (c .Y : ℝ) * (cutValue grid cut (selected grid admitted face .Y true) -
        cutValue grid cut (selected grid admitted face .Y false)) := by
  have xp := cut_value_horizontal grid admitted cut face .X true (by intro impossible; cases impossible)
  have xm := cut_value_horizontal grid admitted cut face .X false (by intro impossible; cases impossible)
  have zp := cut_value_horizontal grid admitted cut face .Z true (by intro impossible; cases impossible)
  have zm := cut_value_horizontal grid admitted cut face .Z false (by intro impossible; cases impossible)
  simp only [gather, boundaryValue, Fin.sum_univ_three, SourceBridge.axisOf_number,
    Fin.val_zero, Fin.val_one, xp, xm, zp, zm]
  ring

theorem positive_contribution (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (kernel : InteriorKernel grid) (face origin : Faces grid) (direction : Axis3) :
    interiorContribution grid kernel face (selected grid admitted origin direction true) =
      (if face = origin then interiorValue grid kernel (selected grid admitted origin direction true) else 0) -
      (if Viscosity.neighbor grid admitted origin direction = some face then
        interiorValue grid kernel (selected grid admitted origin direction true) else 0) := by
  classical
  cases query : selected grid admitted origin direction true with
  | interior minus plus first second =>
    have same := selected_position grid admitted origin minus plus first second direction true query
    simp only [↓reduceIte] at same
    subst minus
    have meaning := selected_interior_meaning grid admitted origin origin plus first second direction true query
    have neighbor := Gather.forward_eq_of_source grid admitted origin plus direction meaning.positive_neighbor
    simp only [interiorContribution, interiorValue, neighbor, Option.some.injEq, eq_comm]
  | normalCut tag stored => simp only [interiorContribution, interiorValue, ite_self, sub_self]
  | closedWall tag => simp only [interiorContribution, interiorValue, ite_self, sub_self]

theorem negative_value (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (kernel : InteriorKernel grid) (face : Faces grid) (direction : Axis3) :
    interiorValue grid kernel (selected grid admitted face direction false) =
      match Gather.backward grid admitted face direction with
      | none => 0
      | some previous => interiorValue grid kernel (selected grid admitted previous direction true) := by
  cases back : Gather.backward grid admitted face direction with
  | none =>
    cases query : selected grid admitted face direction false with
    | interior minus plus first second =>
      have meaning := selected_interior_meaning grid admitted face minus plus first second direction false query
      have raw := Gather.backward_source grid admitted face direction
      simp only [back, Option.map_none] at raw
      have present := meaning.input_neighbor
      simp only [Bool.false_eq_true, ↓reduceIte] at present
      have impossible := Result.ok.inj (raw.symm.trans present)
      cases impossible
    | normalCut tag stored => rfl
    | closedWall tag => rfl
  | some previous =>
    have raw := Gather.backward_source grid admitted face direction
    simp only [back, Option.map_some] at raw
    obtain ⟨first, second, query⟩ := selected_of_neighbor grid admitted face previous direction false raw
    simp only [Bool.false_eq_true, ↓reduceIte] at query
    have normalized := (selected_opposites grid admitted face previous face first second direction false query).1
    simp only [query, normalized, interiorValue]

theorem incoming_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (kernel : InteriorKernel grid) (face : Faces grid) (direction : Axis3) :
    (∑ origin : Faces grid, if Viscosity.neighbor grid admitted origin direction = some face then
      interiorValue grid kernel (selected grid admitted origin direction true) else 0) =
      interiorValue grid kernel (selected grid admitted face direction false) := by
  classical
  rw [negative_value]
  simp_rw [Gather.forward_iff_backward grid admitted _ face direction]
  cases query : Gather.backward grid admitted face direction with
  | none => simp only [reduceCtorEq, ↓reduceIte, sum_const_zero]
  | some previous => simp only [Option.some.injEq, sum_ite_eq, mem_univ, ite_true]

theorem cut_contribution (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (kernel : CutKernel grid) (face origin : Faces grid) (forward : Bool) :
    cutContribution grid kernel face (selected grid admitted origin .Y forward) =
      if face = origin then cutValue grid kernel (selected grid admitted origin .Y forward) else 0 := by
  classical
  cases query : selected grid admitted origin .Y forward with
  | interior minus plus first second => simp only [cutContribution, cutValue, ite_self]
  | normalCut tag stored =>
    have same := (selected_cut_meaning grid admitted origin stored .Y forward tag query).2.1
    subst stored
    simp only [cutContribution, cutValue]
  | closedWall tag => simp only [cutContribution, cutValue, ite_self]

theorem cut_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (kernel : CutKernel grid) (face : Faces grid) (forward : Bool) :
    (∑ origin, cutContribution grid kernel face (selected grid admitted origin .Y forward)) =
      cutValue grid kernel (selected grid admitted face .Y forward) := by
  classical
  simp_rw [cut_contribution grid admitted kernel face _ forward]
  simp only [sum_ite_eq, mem_univ, ite_true]

/-- The independently queried real row equals the canonical shared scatter.
All inverse and normalized-record contacts were proved from source calls. -/
theorem gather_eq_scatter (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (interior : InteriorKernel grid) (cut : CutKernel grid) (face : Faces grid) :
    gather grid admitted c interior cut face = scatter grid admitted c interior cut face := by
  classical
  have edges : (∑ direction : Fin 3, ∑ origin : Faces grid, (c (SourceBridge.axisOf direction) : ℝ) *
      interiorContribution grid interior face (selected grid admitted origin (SourceBridge.axisOf direction) true)) =
      ∑ direction : Fin 3, (c (SourceBridge.axisOf direction) : ℝ) *
        (interiorValue grid interior (selected grid admitted face (SourceBridge.axisOf direction) true) -
          interiorValue grid interior (selected grid admitted face (SourceBridge.axisOf direction) false)) := by
    apply sum_congr rfl
    intro direction _
    simp_rw [positive_contribution grid admitted interior face]
    rw [← mul_sum, sum_sub_distrib, incoming_sum]
    simp only [sum_ite_eq, mem_univ, ite_true]
  rw [gather_parts, scatter, edges, cut_sum, cut_sum]
  ring

end
end Navier.Channel3.CenteredFlux
