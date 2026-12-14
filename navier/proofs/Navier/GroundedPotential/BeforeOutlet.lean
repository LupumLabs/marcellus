import Navier.GroundedPotential.Conservation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! Outlet-row obstruction for the prescribed local pair immediately before the outlet. -/

open scoped BigOperators

namespace Navier.GroundedPotential.BeforeOutlet

/-- An outlet cell in the grounded plane has no inlet source and no outward active
axial neighbour. The row keeps the original coefficient-two ground. -/
structure Outlet {Cell : Type*} (graph : Graph Cell) (cell : Cell) : Prop where
  grounded : graph.outlet cell = true
  noInlet : graph.inlet cell = false
  noForward : graph.neighbor cell .xMax = none

theorem Outlet.of_voxel {mask : Mask} (axial : 2 ≤ mask.size.nx) (cell : mask.Active)
    (grounded : mask.graph.outlet cell = true) : Outlet mask.graph cell := by
  have last : cell.val.x + 1 = mask.size.nx := by
    simpa [Mask.graph, Dimensions.outlet] using grounded
  have notInlet : cell.val.x ≠ 0 := by omega
  refine ⟨grounded, ?_, ?_⟩
  · simp [Mask.graph, Dimensions.inlet, notInlet]
  · simp [Mask.graph, Cell.step, Mask.contains, Dimensions.inBounds, last]

private def outletFaces : Finset Face := {.xMin, .yMin, .yMax, .zMin, .zMax}

private def neighborValue {Cell : Type*} (graph : Graph Cell) (potential : Cell → ℝ)
    (cell : Cell) (face : Face) : ℝ :=
  (graph.neighbor cell face).elim 0 potential

private theorem outletFaceSum {values : Face → ℝ} (noForward : values .xMax = 0) :
    (∑ face ∈ outletFaces, values face) = Face.sum values := by
  simp [outletFaces, Face.sum, noForward, add_assoc]

/-- Any selected outlet-neighbour contributions sum to at most seven times the
cell potential. Sealing only decreases the active degree. -/
private theorem selected_neighbors_le {Cell : Type*} (graph : Graph Cell)
    (potential : Cell → ℝ) (solved : graph.Solution potential) (nonnegative : ∀ p, 0 ≤ potential p)
    {cell : Cell} (outlet : Outlet graph cell) (selected : Finset Face)
    (valid : selected ⊆ outletFaces) :
    (∑ face ∈ selected, neighborValue graph potential cell face) ≤ 7 * potential cell := by
  let value := neighborValue graph potential cell
  let difference := graph.difference potential cell
  have part (face : Face) : difference face + value face ≤ potential cell := by
    cases h : graph.neighbor cell face with
    | none => simpa [difference, value, neighborValue, Graph.difference, h] using nonnegative cell
    | some p => simp [difference, value, neighborValue, Graph.difference, h]
  have rowBound : (∑ face ∈ outletFaces, (difference face + value face)) ≤ 5 * potential cell := by
    calc
      _ ≤ ∑ face ∈ outletFaces, potential cell := Finset.sum_le_sum (fun face _ ↦ part face)
      _ = _ := by
        have card : outletFaces.card = 5 := by decide
        simp [card]
  have differenceZero : difference .xMax = 0 := by simp [difference, Graph.difference, outlet.noForward]
  have row := solved cell
  change Face.sum difference + graph.ground potential cell = graph.source 1 cell at row
  simp only [Graph.ground, Graph.source, outlet.grounded, outlet.noInlet,
    Bool.false_eq_true, if_true, if_false] at row
  rw [Finset.sum_add_distrib, outletFaceSum differenceZero] at rowBound
  have allBound : (∑ face ∈ outletFaces, value face) ≤ 7 * potential cell := by linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg valid (fun face _ _ ↦ ?_)).trans allBound
  cases h : graph.neighbor cell face with
  | none => simp [neighborValue, h]
  | some p => simpa [neighborValue, h] using nonnegative p

/-- The two central cells and the eight distinct outlet contributions. The
direction names refer to the lower and upper incident cells of a shared z face. -/
structure Patch (Cell : Type*) where
  lowerCenter : Cell
  upperCenter : Cell
  lower : Cell
  upper : Cell
  lowerYMin : Cell
  lowerYMax : Cell
  lowerZMin : Cell
  upperYMin : Cell
  upperYMax : Cell
  upperZMax : Cell

def Patch.outletCells {Cell : Type*} (patch : Patch Cell) : List Cell :=
  [patch.lower, patch.upper, patch.lowerYMin, patch.lowerYMax, patch.lowerZMin,
    patch.upperYMin, patch.upperYMax, patch.upperZMax]

/-- Incidence of the requested pair immediately before a full outlet plane.
The side conditions on the centres used here are precisely those that place the
eight cells inside that plane. The two compulsory transverse squares are kept. -/
structure Placement {Cell : Type*} (graph : Graph Cell) (patch : Patch Cell) : Prop where
  distinctOutlets : patch.outletCells.Nodup
  grounded : ∀ cell ∈ patch.outletCells, Outlet graph cell
  lowerCenterInterior : graph.outlet patch.lowerCenter = false
  upperCenterInterior : graph.outlet patch.upperCenter = false
  lowerCenterForward : graph.neighbor patch.lowerCenter .xMax = some patch.lower
  upperCenterForward : graph.neighbor patch.upperCenter .xMax = some patch.upper
  shared : graph.neighbor patch.lowerCenter .zMax = some patch.upperCenter
  lowerRow : ∀ face, graph.neighbor patch.lower face = match face with
    | .xMin => some patch.lowerCenter
    | .xMax => none
    | .yMin => some patch.lowerYMin
    | .yMax => some patch.lowerYMax
    | .zMin => some patch.lowerZMin
    | .zMax => some patch.upper
  upperRow : ∀ face, graph.neighbor patch.upper face = match face with
    | .xMin => some patch.upperCenter
    | .xMax => none
    | .yMin => some patch.upperYMin
    | .yMax => some patch.upperYMax
    | .zMin => some patch.lower
    | .zMax => some patch.upperZMax
  lowerYMinIn : graph.neighbor patch.lowerYMin .yMax = some patch.lower
  lowerYMinAcross : graph.neighbor patch.lowerYMin .zMax = some patch.upperYMin
  lowerYMaxIn : graph.neighbor patch.lowerYMax .yMin = some patch.lower
  lowerYMaxAcross : graph.neighbor patch.lowerYMax .zMax = some patch.upperYMax
  upperYMinIn : graph.neighbor patch.upperYMin .yMax = some patch.upper
  upperYMinAcross : graph.neighbor patch.upperYMin .zMin = some patch.lowerYMin
  upperYMaxIn : graph.neighbor patch.upperYMax .yMin = some patch.upper
  upperYMaxAcross : graph.neighbor patch.upperYMax .zMin = some patch.lowerYMax
  lowerZMinIn : graph.neighbor patch.lowerZMin .zMax = some patch.lower
  lowerZMinSide : ∃ cell, graph.neighbor patch.lowerZMin .yMin = some cell

/-- Necessary opening area for the original rates when the two forward ports
lie on the full outlet. `placement` supplies the indicated lattice incidences
and distinctness. `outletBalance` supplies the total from the full-plane
flux identity with unit inlet forcing. Farther upstream the forward ports do
not have either these grounded rows or their contribution to this outlet sum. -/
theorem openingArea_ge_of_prescribed_rates {Cell : Type*} (graph : Graph Cell)
    (potential : Cell → ℝ) (solved : graph.Solution potential) (nonnegative : ∀ p, 0 ≤ potential p)
    (patch : Patch Cell) (placement : Placement graph patch) {outlets : Finset Cell}
    (allOutlets : ∀ p, graph.outlet p = true → p ∈ outlets) {openingArea : ℕ}
    (outletBalance : 2 * (∑ p ∈ outlets, potential p) = (openingArea : ℝ))
    (sharedZero : graph.outward 1 potential patch.lowerCenter .zMax = 0)
    (lowerFlux : graph.outward 1 potential patch.lowerCenter .xMax = 7 / 2)
    (upperFlux : graph.outward 1 potential patch.upperCenter .xMax = 1 / 2) :
    64 ≤ openingArea := by
  let offset := potential patch.lowerCenter
  simp only [Graph.outward, Graph.difference, placement.shared, add_zero] at sharedZero
  have centerUpper : potential patch.upperCenter = offset := (sub_eq_zero.mp sharedZero).symm
  simp only [Graph.outward, Graph.difference, Graph.ground, placement.lowerCenterForward,
    placement.lowerCenterInterior, Bool.false_eq_true, if_false, add_zero] at lowerFlux
  simp only [Graph.outward, Graph.difference, Graph.ground, placement.upperCenterForward,
    placement.upperCenterInterior, Bool.false_eq_true, if_false, add_zero] at upperFlux
  have lowerValue : potential patch.lower = offset - 7 / 2 := by dsimp only [offset]; linarith
  have upperValue : potential patch.upper = offset - 1 / 2 := by linarith
  have lowerOutlet := placement.grounded patch.lower (by simp [Patch.outletCells])
  have upperOutlet := placement.grounded patch.upper (by simp [Patch.outletCells])
  have lowerEquation := solved patch.lower
  have upperEquation := solved patch.upper
  simp only [Graph.row, Graph.difference, Face.sum, Graph.ground, Graph.source, placement.lowerRow,
    lowerOutlet.grounded, lowerOutlet.noInlet, Bool.false_eq_true, if_true,
    if_false] at lowerEquation
  simp only [Graph.row, Graph.difference, Face.sum, Graph.ground, Graph.source, placement.upperRow,
    upperOutlet.grounded, upperOutlet.noInlet, Bool.false_eq_true, if_true,
    if_false] at upperEquation
  have lowerTriple : potential patch.lowerYMin + potential patch.lowerYMax +
      potential patch.lowerZMin = 5 * offset - 24 := by
    rw [lowerValue, upperValue] at lowerEquation
    dsimp only [offset] at lowerEquation ⊢
    linarith
  have upperTriple : potential patch.upperYMin + potential patch.upperYMax +
      potential patch.upperZMax = 5 * offset := by
    rw [lowerValue, upperValue, centerUpper] at upperEquation
    linarith
  have selected cell (inPatch : cell ∈ patch.outletCells) (faces : Finset Face)
      (valid : faces ⊆ outletFaces) :=
    selected_neighbors_le graph potential solved nonnegative (placement.grounded cell inPatch) faces valid
  have boundLowerYMin := selected patch.lowerYMin (by simp [Patch.outletCells]) {.yMax, .zMax} (by decide)
  simp [neighborValue, placement.lowerYMinIn, placement.lowerYMinAcross] at boundLowerYMin
  have boundLowerYMax := selected patch.lowerYMax (by simp [Patch.outletCells]) {.yMin, .zMax} (by decide)
  simp [neighborValue, placement.lowerYMaxIn, placement.lowerYMaxAcross] at boundLowerYMax
  have boundUpperYMin := selected patch.upperYMin (by simp [Patch.outletCells]) {.yMax, .zMin} (by decide)
  simp [neighborValue, placement.upperYMinIn, placement.upperYMinAcross] at boundUpperYMin
  have boundUpperYMax := selected patch.upperYMax (by simp [Patch.outletCells]) {.yMin, .zMin} (by decide)
  simp [neighborValue, placement.upperYMaxIn, placement.upperYMaxAcross] at boundUpperYMax
  obtain ⟨side, sideEdge⟩ := placement.lowerZMinSide
  have boundLowerZMin := selected patch.lowerZMin (by simp [Patch.outletCells]) {.zMax, .yMin} (by decide)
  simp [neighborValue, placement.lowerZMinIn, sideEdge] at boundLowerZMin
  have upperMinBound : potential patch.upper / 7 ≤ potential patch.upperYMin := by
    linarith [nonnegative patch.lowerYMin]
  have upperMaxBound : potential patch.upper / 7 ≤ potential patch.upperYMax := by
    linarith [nonnegative patch.lowerYMax]
  have outerBound : potential patch.lower / 7 ≤ potential patch.lowerZMin := by
    linarith [nonnegative side]
  have offsetLower : (2203 / 444 : ℝ) ≤ offset := by
    linarith only [lowerTriple, lowerValue, upperValue, boundLowerYMin, boundLowerYMax, upperMinBound,
      upperMaxBound, outerBound]
  let eight : Finset Cell := ⟨patch.outletCells, placement.distinctOutlets⟩
  have included : eight ⊆ outlets := by
    intro p hp
    have inPatch : p ∈ patch.outletCells := hp
    exact allOutlets p (placement.grounded p inPatch).grounded
  have summed := Finset.sum_le_sum_of_subset_of_nonneg (f := potential) included
    (fun cell _ _ ↦ nonnegative cell)
  change (patch.outletCells.map potential).sum ≤ ∑ p ∈ outlets, potential p at summed
  simp only [Patch.outletCells, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at summed
  have areaBound : (2334 / 37 : ℝ) ≤ openingArea := by
    linarith only [outletBalance, offsetLower, summed, lowerValue, upperValue, lowerTriple, upperTriple]
  have realArea : (63 : ℝ) < openingArea := (by norm_num : (63 : ℝ) < 2334 / 37).trans_le areaBound
  have natArea : 63 < openingArea := by exact_mod_cast realArea
  exact natArea

/-- The placed patch forces this opening area in an admissible voxel mask.
Nonnegativity and the full-plane flux balance follow from the unit solution. -/
theorem openingArea_ge_of_voxel_placement {mask : Mask}
    (admissible : mask.Admissible) (patch : Patch mask.Active)
    (placement : Placement mask.graph patch) {potential : mask.Active → ℝ}
    (solved : mask.graph.Solution potential)
    (sharedZero : mask.graph.outward 1 potential patch.lowerCenter .zMax = 0)
    (lowerFlux : mask.graph.outward 1 potential patch.lowerCenter .xMax = 7 / 2)
    (upperFlux : mask.graph.outward 1 potential patch.upperCenter .xMax = 1 / 2) :
    64 ≤ mask.size.ny * mask.size.nz :=
  openingArea_ge_of_prescribed_rates mask.graph potential solved
    (mask.graph.solution_nonnegative admissible.outletReachable solved) patch placement
    (outlets := mask.outlets) (fun p outlet ↦ (mask.mem_outlets p).2 outlet)
    (by simpa only [Nat.cast_mul] using mask.outlet_flux_balance admissible solved)
    sharedZero lowerFlux upperFlux

end Navier.GroundedPotential.BeforeOutlet
