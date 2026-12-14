import Navier.StretchingSource.Funs
import Navier.Grid3Source.StressIncidence

/-! The selected Rust root returns cell anchors for collocated velocity
differences. The existing stress source supplies the oriented face pairs. -/

namespace Navier.StretchingSource

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3.stress
open NavierStretchingSource.cartesian.grid3.stretching
open Navier.Grid3 Navier.Grid3.FaceTable Navier.Grid3.MomentumTransport

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

structure PairEdgeAnchors (grid : Layout3) where
  here : Cells grid
  backComponent : Cells grid
  backDirection : Cells grid
  backBoth : Cells grid

def pairEdgeAnchors (cell : Cells grid) (component direction : Fin 3) : PairEdgeAnchors grid where
  here := cell
  backComponent := shift grid admitted component false cell
  backDirection := shift grid admitted direction false cell
  backBoth := shift grid admitted direction false (shift grid admitted component false cell)

private theorem captured_cells :
    NavierStretchingSource.cartesian.grid3.layout.Layout3.impl.cells = Layout3.impl.cells := rfl

private theorem captured_neighbor :
    NavierStretchingSource.cartesian.grid3.layout.Layout3.neighbor = Layout3.neighbor := rfl

private theorem captured_axis_index (axis : Fin 3) :
    NavierStretchingSource.cartesian.grid3.Axis3.index (axisOf axis) =
      ok (wordOfFin 3#usize axis) := by
  fin_cases axis <;> rfl

private theorem axis_words_ne (component direction : Fin 3) (different : component ≠ direction) :
    wordOfFin 3#usize component ≠ wordOfFin 3#usize direction := by
  intro same
  apply different
  apply Fin.ext
  simpa only [wordOfFin_val] using congrArg UScalar.val same

private theorem cell_word_inside (cell : Cells grid) : ¬wordOfFin grid.cells cell ≥ grid.cells := by
  simpa only [UScalar.le_equiv, wordOfFin_val] using Nat.not_le.mpr cell.isLt

theorem stretching_sites_out_of_range (cell : Usize) (component direction : Axis3)
    (outside : grid.cells.val ≤ cell.val) : stretching_sites grid cell component direction = ok none := by
  have ge : cell ≥ grid.cells := (UScalar.le_equiv _ _).mpr outside
  simp only [stretching_sites, captured_cells, Layout3.impl.cells, bind_tc_ok, ge, ite_true]

theorem normal_sites_source (cell : Cells grid) (component : Fin 3) :
    stretching_sites grid (wordOfFin grid.cells cell) (axisOf component) (axisOf component) =
      ok (some (.Normal (wordOfFin grid.cells cell))) := by
  simp only [stretching_sites, captured_cells, Layout3.impl.cells, bind_tc_ok, cell_word_inside,
    ite_false, captured_axis_index, ite_true]

theorem pair_edge_sites_source (cell : Cells grid) (component direction : Fin 3)
    (different : component ≠ direction) :
    let anchors := pairEdgeAnchors grid admitted cell component direction
    stretching_sites grid (wordOfFin grid.cells cell) (axisOf component) (axisOf direction) =
      ok (some (.PairEdges (wordOfFin grid.cells anchors.here) (wordOfFin grid.cells anchors.backComponent)
        (wordOfFin grid.cells anchors.backDirection) (wordOfFin grid.cells anchors.backBoth))) := by
  have bc := shift_source grid admitted component false cell
  have bd := shift_source grid admitted direction false cell
  have both := shift_source grid admitted direction false (shift grid admitted component false cell)
  simp only [pairEdgeAnchors, stretching_sites, captured_cells, Layout3.impl.cells, bind_tc_ok,
    cell_word_inside, ite_false, captured_axis_index, axis_words_ne component direction different,
    captured_neighbor, bc, bd, both]

def expectedSites (cell : Cells grid) (component direction : Fin 3) : StretchingSites3 :=
  if component = direction then .Normal (wordOfFin grid.cells cell)
  else
    let anchors := pairEdgeAnchors grid admitted cell component direction
    .PairEdges (wordOfFin grid.cells anchors.here) (wordOfFin grid.cells anchors.backComponent)
      (wordOfFin grid.cells anchors.backDirection) (wordOfFin grid.cells anchors.backBoth)

theorem stretching_sites_source (cell : Cells grid) (component direction : Fin 3) :
    stretching_sites grid (wordOfFin grid.cells cell) (axisOf component) (axisOf direction) =
      ok (some (expectedSites grid admitted cell component direction)) := by
  by_cases same : component = direction
  · subst direction
    simpa only [expectedSites, ite_true] using normal_sites_source grid cell component
  · simpa only [expectedSites, if_neg same] using pair_edge_sites_source grid admitted cell component direction same

include admitted in
theorem stretching_sites_refusal_iff (cell : Usize) (component direction : Axis3) :
    stretching_sites grid cell component direction = ok none ↔ grid.cells.val ≤ cell.val := by
  constructor
  · intro refused
    by_contra outside
    let typed : Cells grid := ⟨cell.val, by omega⟩
    have same : wordOfFin grid.cells typed = cell := by
      apply UScalar.eq_of_val_eq
      rw [wordOfFin_val]
    have called := stretching_sites_source grid admitted typed (axisPosition component) (axisPosition direction)
    rw [same, axisOf_position, axisOf_position, refused] at called
    cases called
  · exact stretching_sites_out_of_range grid cell component direction

theorem successful_sites (cell : Usize) (component direction : Axis3) (sites : StretchingSites3)
    (actual : stretching_sites grid cell component direction = ok (some sites)) :
    ∃ typed : Cells grid, cell = wordOfFin grid.cells typed ∧
      sites = expectedSites grid admitted typed (axisPosition component) (axisPosition direction) := by
  have inside : cell.val < grid.cells.val := by
    by_contra outside
    rw [stretching_sites_out_of_range grid cell component direction (by omega)] at actual
    cases actual
  let typed : Cells grid := ⟨cell.val, inside⟩
  have same : cell = wordOfFin grid.cells typed := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
  have called := stretching_sites_source grid admitted typed (axisPosition component) (axisPosition direction)
  rw [← same, axisOf_position, axisOf_position, actual] at called
  exact ⟨typed, same, Option.some.inj (Result.ok.inj called)⟩

def anchorsInRange : StretchingSites3 → Prop
  | .Normal anchor => anchor.val < grid.cells.val
  | .PairEdges here backComponent backDirection backBoth =>
    here.val < grid.cells.val ∧ backComponent.val < grid.cells.val ∧
    backDirection.val < grid.cells.val ∧ backBoth.val < grid.cells.val

include admitted in
theorem sites_bounds (cell : Usize) (component direction : Axis3) (sites : StretchingSites3)
    (actual : stretching_sites grid cell component direction = ok (some sites)) :
    anchorsInRange grid sites := by
  obtain ⟨typed, _, rfl⟩ := successful_sites grid admitted cell component direction sites actual
  by_cases same : axisPosition component = axisPosition direction
  · simpa only [expectedSites, if_pos same, anchorsInRange, wordOfFin_val] using typed.isLt
  · let anchors := pairEdgeAnchors grid admitted typed (axisPosition component) (axisPosition direction)
    simp only [expectedSites, if_neg same, anchorsInRange, wordOfFin_val]
    exact ⟨anchors.here.isLt, anchors.backComponent.isLt, anchors.backDirection.isLt, anchors.backBoth.isLt⟩

/-- Compose the two translated providers with the observer's normal and edge
orientations. This composition describes the index reads in Lean. -/
def centeredPairs (cell : Usize) (component direction : Axis3) :
    Result (Option (List StressDifference3)) := do
  let selected ← stretching_sites grid cell component direction
  match selected with
  | none => ok none
  | some (.Normal anchor) =>
    let pair ← velocity_pair grid anchor component direction false
    ok (pair.map fun value => [value])
  | some (.PairEdges here backComponent backDirection backBoth) =>
    let herePair ← velocity_pair grid here component direction true
    let directionPair ← velocity_pair grid backDirection component direction true
    let componentPair ← velocity_pair grid backComponent component direction true
    let bothPair ← velocity_pair grid backBoth component direction true
    match herePair, directionPair, componentPair, bothPair with
    | some here, some backDirection, some backComponent, some backBoth =>
      ok (some [here, backDirection, backComponent, backBoth])
    | _, _, _, _ => ok none

theorem normal_pairs_source (cell : Cells grid) (component : Fin 3) :
    centeredPairs grid (wordOfFin grid.cells cell) (axisOf component) (axisOf component) =
      ok (some [Grid3Source.StressIncidence.pair grid admitted cell component component false]) := by
  simp only [centeredPairs, normal_sites_source, Grid3Source.StressIncidence.pair_source grid admitted,
    bind_tc_ok, Option.map]

theorem pair_edge_pairs_source (cell : Cells grid) (component direction : Fin 3)
    (different : component ≠ direction) :
    let anchors := pairEdgeAnchors grid admitted cell component direction
    let pair anchor := Grid3Source.StressIncidence.pair grid admitted anchor component direction true
    centeredPairs grid (wordOfFin grid.cells cell) (axisOf component) (axisOf direction) =
      ok (some [pair anchors.here, pair anchors.backDirection, pair anchors.backComponent, pair anchors.backBoth]) := by
  simp only [centeredPairs, pair_edge_sites_source grid admitted cell component direction different,
    Grid3Source.StressIncidence.pair_source grid admitted, bind_tc_ok]

end

end Navier.StretchingSource
