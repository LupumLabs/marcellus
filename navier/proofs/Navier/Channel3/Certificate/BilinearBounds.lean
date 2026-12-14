import Navier.Channel3.Certificate.Counted

/-! Directional flux bounds from actual source partial-neighbor queries. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate

open FaceTable CenteredSelectors CenteredFlux CenteredTransport
noncomputable section

def neighborSide (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) : Option (Faces grid) :=
  if forward then Viscosity.neighbor grid admitted face direction else Gather.backward grid admitted face direction

def optionalValue (grid : ChannelLayout3) (u : Faces grid → ℝ) : Option (Faces grid) → ℝ
  | none => 0
  | some face => u face

def boundaryNeighbor (grid : ChannelLayout3) (forward : Bool) : Boundary grid → Option (Faces grid)
  | .interior minus plus _ _ => some (if forward then plus else minus)
  | _ => none

theorem side_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) :
    ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) direction forward =
      ok ((neighborSide grid admitted face direction forward).map (wordOfFin grid.faces)) := by
  cases forward with
  | false => exact Gather.backward_source grid admitted face direction
  | true => exact Viscosity.neighbor_source grid admitted face direction

theorem side_reverse (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (first second : Faces grid) (direction : Axis3) (forward : Bool) :
    neighborSide grid admitted first direction forward = some second ↔
      neighborSide grid admitted second direction (!forward) = some first := by
  cases forward with
  | false => exact (Gather.forward_iff_backward grid admitted second first direction).symm
  | true => exact Gather.forward_iff_backward grid admitted first second direction

theorem side_from_selected (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) :
    neighborSide grid admitted face direction forward =
      boundaryNeighbor grid forward (selected grid admitted face direction forward) := by
  cases query : selected grid admitted face direction forward with
  | interior minus plus first second =>
    have raw := (selected_interior_meaning grid admitted face minus plus first second direction forward query).input_neighbor
    cases forward with
    | false => exact Gather.backward_eq_of_source grid admitted face minus direction raw
    | true => exact Gather.forward_eq_of_source grid admitted face plus direction raw
  | normalCut tag stored =>
    cases step : neighborSide grid admitted face direction forward with
    | none => rfl
    | some next =>
      have raw := side_source grid admitted face direction forward
      rw [step, Option.map_some] at raw
      obtain ⟨first, second, interior⟩ := selected_of_neighbor grid admitted face next direction forward raw
      rw [query] at interior
      cases interior
  | closedWall tag =>
    cases step : neighborSide grid admitted face direction forward with
    | none => rfl
    | some next =>
      have raw := side_source grid admitted face direction forward
      rw [step, Option.map_some] at raw
      obtain ⟨first, second, interior⟩ := selected_of_neighbor grid admitted face next direction forward raw
      rw [query] at interior
      cases interior

theorem optional_square_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (direction : Axis3) (forward : Bool) :
    (∑ face, optionalValue grid u (neighborSide grid admitted face direction forward) ^ 2) ≤ squaredNorm grid u := by
  classical
  have expand (result : Option (Faces grid)) : optionalValue grid u result ^ 2 =
      ∑ target, if result = some target then u target ^ 2 else 0 := by
    cases result <;> simp [optionalValue]
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [side_reverse grid admitted _ _ direction forward]
  apply sum_le_sum
  intro target _
  cases neighborSide grid admitted target direction (!forward) with
  | none => simp [sq_nonneg]
  | some previous => simp

def sideFlux (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (v w : Faces grid → ℝ) (direction : Axis3) (forward : Bool) (face : Faces grid) : ℝ :=
  boundaryValue grid (kernel grid v w) (cut grid v w) (selected grid admitted face direction forward)

theorem side_square_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (v w : Faces grid → ℝ) (direction : Axis3) (forward : Bool) (face : Faces grid) :
    sideFlux grid admitted v w direction forward face ^ 2 ≤
      componentSquared grid admitted v direction / 2 *
        (w face ^ 2 + optionalValue grid w (neighborSide grid admitted face direction forward) ^ 2) := by
  cases query : selected grid admitted face direction forward with
  | interior minus plus first second =>
    have components := selected_components grid admitted face minus plus first second direction forward query
    have advector := component_average grid admitted v direction first second components.2.2.1 components.2.2.2
    have position := selected_position grid admitted face minus plus first second direction forward query
    have transported : ((w minus + w plus) / 2) ^ 2 ≤
        (w face ^ 2 + optionalValue grid w (neighborSide grid admitted face direction forward) ^ 2) / 2 := by
      rw [side_from_selected, query]
      cases forward <;> simp only [boundaryNeighbor, optionalValue, Bool.false_eq_true, ↓reduceIte] at position ⊢
      all_goals rw [position]
      all_goals nlinarith [sq_nonneg (w minus - w plus)]
    calc
      sideFlux grid admitted v w direction forward face ^ 2 =
          ((v first + v second) / 2) ^ 2 * ((w minus + w plus) / 2) ^ 2 := by
        simp only [sideFlux, query, boundaryValue, interiorValue, cutValue, kernel, add_zero, mul_pow]
      _ ≤ componentSquared grid admitted v direction *
          ((w face ^ 2 + optionalValue grid w (neighborSide grid admitted face direction forward) ^ 2) / 2) :=
        mul_le_mul advector transported (sq_nonneg _) (component_nonnegative grid admitted v direction)
      _ = _ := by ring
  | normalCut tag stored =>
    have meaning := selected_cut_meaning grid admitted face stored direction forward tag query
    have same := meaning.2.1
    subst stored
    have component : axis grid admitted face = direction := meaning.2.2.2.1.trans meaning.2.2.1.symm
    have value := component_point grid admitted v direction face component
    have scaled := mul_le_mul_of_nonneg_right value (sq_nonneg (w face))
    have nonnegative := mul_nonneg (component_nonnegative grid admitted v direction) (sq_nonneg (w face))
    simp only [sideFlux, query, boundaryValue, interiorValue, cutValue, cut, zero_add]
    rw [side_from_selected, query]
    simp only [boundaryNeighbor, optionalValue, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
    nlinarith
  | closedWall tag =>
    simp only [sideFlux, query, boundaryValue, interiorValue, cutValue, zero_add, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    exact mul_nonneg (div_nonneg (component_nonnegative grid admitted v direction) (by norm_num))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem side_squared (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (v w : Faces grid → ℝ) (direction : Axis3) (forward : Bool) :
    squaredNorm grid (sideFlux grid admitted v w direction forward) ≤
      componentSquared grid admitted v direction * squaredNorm grid w := by
  have shifted := optional_square_sum grid admitted w direction forward
  calc
    squaredNorm grid (sideFlux grid admitted v w direction forward) ≤
        ∑ face, componentSquared grid admitted v direction / 2 *
          (w face ^ 2 + optionalValue grid w (neighborSide grid admitted face direction forward) ^ 2) :=
      sum_le_sum (fun face _ => side_square_point grid admitted v w direction forward face)
    _ = componentSquared grid admitted v direction / 2 * (squaredNorm grid w +
        ∑ face, optionalValue grid w (neighborSide grid admitted face direction forward) ^ 2) := by
      simp only [squaredNorm, mul_add, mul_sum, sum_add_distrib]
    _ ≤ componentSquared grid admitted v direction / 2 * (squaredNorm grid w + squaredNorm grid w) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl shifted)
        (div_nonneg (component_nonnegative grid admitted v direction) (by norm_num))
    _ = _ := by ring

def directional (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (v w : Faces grid → ℝ) (direction : Axis3) : Faces grid → ℝ :=
  sideFlux grid admitted v w direction true - sideFlux grid admitted v w direction false

theorem directional_squared (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (v w : Faces grid → ℝ) (direction : Axis3) :
    squaredNorm grid (directional grid admitted v w direction) ≤
      4 * componentSquared grid admitted v direction * squaredNorm grid w := by
  have pointwise : squaredNorm grid (directional grid admitted v w direction) ≤
      2 * squaredNorm grid (sideFlux grid admitted v w direction true) +
        2 * squaredNorm grid (sideFlux grid admitted v w direction false) := by
    simp only [squaredNorm, directional, Pi.sub_apply, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro face _
    nlinarith [sq_nonneg (sideFlux grid admitted v w direction true face + sideFlux grid admitted v w direction false face)]
  have positive := side_squared grid admitted v w direction true
  have negative := side_squared grid admitted v w direction false
  linarith


local instance : DecidableEq Axis3 := Classical.decEq _

theorem thin_no_normal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (thin : ny grid = 1) (face : Faces grid) : axis grid admitted face ≠ .Y := by
  have count : grid.normal_faces.val = 0 := by rw [admitted.normal_exact, thin]; simp
  rw [(block_description grid admitted face).1]
  simp only [componentAt, count, add_zero]
  split_ifs <;> simp_all

theorem thin_side_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (thin : ny grid = 1) (v w : Faces grid → ℝ) (forward : Bool) (face : Faces grid) :
    sideFlux grid admitted v w .Y forward face = 0 := by
  cases query : selected grid admitted face .Y forward with
  | interior minus plus first second =>
    exact False.elim (thin_no_normal grid admitted thin first
      (selected_components grid admitted face minus plus first second .Y forward query).2.2.1)
  | normalCut tag stored =>
    exact False.elim (thin_no_normal grid admitted thin face
      (selected_cut_meaning grid admitted face stored .Y forward tag query).2.2.2.1)
  | closedWall tag => simp only [sideFlux, query, boundaryValue, interiorValue, cutValue, add_zero]

def activeCoefficient (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (direction : Axis3) : ℝ≥0 :=
  if direction = .Y ∧ ny grid = 1 then 0 else c direction

def activeSquared (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : ℝ :=
  ∑ direction : Fin 3, (activeCoefficient grid c (SourceBridge.axisOf direction) : ℝ) ^ 2

def kappa (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : ℝ := 2 * Real.sqrt (activeSquared grid c)

theorem active_nonnegative (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : 0 ≤ activeSquared grid c :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem active_formula (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) :
    activeSquared grid c = (c .X : ℝ) ^ 2 + (if ny grid = 1 then 0 else (c .Y : ℝ) ^ 2) + (c .Z : ℝ) ^ 2 := by
  simp only [activeSquared, Fin.sum_univ_three, SourceBridge.axisOf_number, Fin.val_zero, Fin.val_one, activeCoefficient]
  by_cases thin : ny grid = 1 <;> simp [thin]

theorem kappa_nonnegative (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : 0 ≤ kappa grid c :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem kappa_squared (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : kappa grid c ^ 2 = 4 * activeSquared grid c := by
  rw [kappa, mul_pow, Real.sq_sqrt (active_nonnegative grid c)]
  norm_num

theorem B_active (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ) (face : Faces grid) :
    B grid admitted c v w face = ∑ direction : Fin 3,
      (activeCoefficient grid c (SourceBridge.axisOf direction) : ℝ) *
        directional grid admitted v w (SourceBridge.axisOf direction) face := by
  change (∑ direction : Fin 3, (c (SourceBridge.axisOf direction) : ℝ) *
    directional grid admitted v w (SourceBridge.axisOf direction) face) = _
  apply sum_congr rfl
  intro direction _
  by_cases omitted : SourceBridge.axisOf direction = .Y ∧ ny grid = 1
  · rw [omitted.1]
    simp [activeCoefficient, omitted.2, directional, thin_side_zero grid admitted omitted.2]
  · simp only [activeCoefficient, omitted, ↓reduceIte]

theorem bilinear_squared (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ) :
    squaredNorm grid (B grid admitted c v w) ≤
      4 * activeSquared grid c * squaredNorm grid v * squaredNorm grid w := by
  have pointwise (face : Faces grid) : B grid admitted c v w face ^ 2 ≤ activeSquared grid c *
      ∑ direction : Fin 3, directional grid admitted v w (SourceBridge.axisOf direction) face ^ 2 := by
    rw [B_active]
    exact sum_mul_sq_le_sq_mul_sq univ _ _
  calc
    squaredNorm grid (B grid admitted c v w) ≤ ∑ face : Faces grid, activeSquared grid c *
        ∑ direction : Fin 3, directional grid admitted v w (SourceBridge.axisOf direction) face ^ 2 :=
      sum_le_sum (fun face _ => pointwise face)
    _ = activeSquared grid c * ∑ direction : Fin 3,
        squaredNorm grid (directional grid admitted v w (SourceBridge.axisOf direction)) := by
      rw [← mul_sum, sum_comm]
      rfl
    _ ≤ activeSquared grid c * ∑ direction : Fin 3,
        4 * componentSquared grid admitted v (SourceBridge.axisOf direction) * squaredNorm grid w :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun direction _ => directional_squared grid admitted v w _))
        (active_nonnegative grid c)
    _ = _ := by rw [← sum_mul, ← mul_sum, components_total]; ring

theorem bilinear_norm (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ) :
    countedNorm grid (B grid admitted c v w) ≤ kappa grid c * countedNorm grid v * countedNorm grid w := by
  apply counted_le_of_squared grid _ _
    (mul_nonneg (mul_nonneg (kappa_nonnegative grid c) (counted_nonnegative grid v)) (counted_nonnegative grid w))
  rw [mul_pow, mul_pow, kappa_squared, counted_squared, counted_squared]
  exact bilinear_squared grid admitted c v w

theorem convection_norm (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (e : Faces grid → ℝ) :
    countedNorm grid (convection grid admitted c e) ≤ kappa grid c * countedNorm grid e ^ 2 := by
  rw [← self_eq]
  simpa only [pow_two, mul_assoc] using bilinear_norm grid admitted c e e

end
end Navier.Channel3.Certificate
