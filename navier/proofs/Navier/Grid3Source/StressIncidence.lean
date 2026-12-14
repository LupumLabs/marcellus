import Navier.Grid3.MomentumStencil
import Navier.Grid3.StressWork

/-! Actual stress-provider calls on the existing admitted Layout3. The selected
indices define exact-real differences and a located force. This construction
does not interpret the native floating stress arithmetic or its returned words. -/

namespace Navier.Grid3Source.StressIncidence

open Aeneas Aeneas.Std Result WP Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3.stress
open Navier.Grid3 Navier.Grid3.FaceTable Navier.Grid3.MomentumTransport
open Navier.Grid3.PeriodicCurlHodge
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

def positiveFace (cell : Cells grid) (component direction : Fin 3) (forward : Bool) : Faces grid :=
  FaceTable.encode grid admitted
    (component, if forward then shift grid admitted direction true cell else cell)

def negativeFace (cell : Cells grid) (component direction : Fin 3) (forward : Bool) : Faces grid :=
  FaceTable.encode grid admitted
    (component, if forward then cell else shift grid admitted direction false cell)

def expectedPair (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    StressDifference3 where
  positive := wordOfFin grid.faces (positiveFace grid admitted cell component direction forward)
  negative := wordOfFin grid.faces (negativeFace grid admitted cell component direction forward)

theorem velocity_pair_out_of_range (cell : Usize) (component direction : Axis3) (forward : Bool)
    (outside : grid.cells.val ≤ cell.val) : velocity_pair grid cell component direction forward = ok none := by
  have ge : cell ≥ grid.cells := (UScalar.le_equiv _ _).mpr outside
  simp only [velocity_pair, Layout3.impl.cells, bind_tc_ok, ge, ite_true]

theorem velocity_pair_source (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    velocity_pair grid (wordOfFin grid.cells cell) (axisOf component) (axisOf direction) forward =
      ok (some (expectedPair grid admitted cell component direction forward)) := by
  have inside : ¬wordOfFin grid.cells cell ≥ grid.cells := by
    simpa only [UScalar.le_equiv, wordOfFin_val] using Nat.not_le.mpr cell.isLt
  have next := shift_source grid admitted direction forward cell
  have here := faceValue_source grid admitted component cell
  have there := faceValue_source grid admitted component (shift grid admitted direction forward cell)
  simp only [velocity_pair, Layout3.impl.cells, bind_tc_ok, inside, ite_false,
    next, here, there]
  cases forward <;> rfl

include admitted in
theorem velocity_pair_refusal_iff (cell : Usize) (component direction : Axis3) (forward : Bool) :
    velocity_pair grid cell component direction forward = ok none ↔ grid.cells.val ≤ cell.val := by
  constructor
  · intro refused
    by_contra outside
    let typed : Cells grid := ⟨cell.val, by omega⟩
    have same : wordOfFin grid.cells typed = cell := by
      apply UScalar.eq_of_val_eq
      simp only [wordOfFin_val]
      rfl
    have called := velocity_pair_source grid admitted typed
      (axisPosition component) (axisPosition direction) forward
    rw [same, axisOf_position, axisOf_position, refused] at called
    cases called
  · exact velocity_pair_out_of_range grid cell component direction forward

theorem pair_getters (pair : StressDifference3) :
    StressDifference3.impl.positive pair = ok pair.positive ∧
      StressDifference3.impl.negative pair = ok pair.negative := ⟨rfl, rfl⟩

theorem pair_bounds (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    (expectedPair grid admitted cell component direction forward).positive.val < grid.faces.val ∧
      (expectedPair grid admitted cell component direction forward).negative.val < grid.faces.val := by
  simp only [expectedPair, wordOfFin_val]
  exact ⟨(positiveFace grid admitted cell component direction forward).isLt,
    (negativeFace grid admitted cell component direction forward).isLt⟩

theorem pair_components (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    (FaceTable.decode grid admitted (positiveFace grid admitted cell component direction forward)).1 = component ∧
      (FaceTable.decode grid admitted (negativeFace grid admitted cell component direction forward)).1 = component := by
  simp only [positiveFace, negativeFace, decode_encode, and_self]

theorem successful_pair (cell : Usize) (component direction : Axis3) (forward : Bool)
    (pair : StressDifference3) (actual : velocity_pair grid cell component direction forward = ok (some pair)) :
    ∃ typed : Cells grid, cell = wordOfFin grid.cells typed ∧
      pair = expectedPair grid admitted typed (axisPosition component) (axisPosition direction) forward := by
  have inside : cell.val < grid.cells.val := by
    by_contra outside
    rw [velocity_pair_out_of_range grid cell component direction forward (by omega)] at actual
    cases actual
  let typed : Cells grid := ⟨cell.val, inside⟩
  have same : cell = wordOfFin grid.cells typed := by
    apply UScalar.eq_of_val_eq
    simp only [wordOfFin_val]
    rfl
  have called := velocity_pair_source grid admitted typed
    (axisPosition component) (axisPosition direction) forward
  rw [← same, axisOf_position, axisOf_position, actual] at called
  exact ⟨typed, same, Option.some.inj (Result.ok.inj called)⟩

def backWords (face : Faces grid) : Triple := Array.make 3#usize
  [wordOfFin grid.cells (shift grid admitted 0 false (FaceTable.tail grid admitted face)),
   wordOfFin grid.cells (shift grid admitted 1 false (FaceTable.tail grid admitted face)),
   wordOfFin grid.cells (shift grid admitted 2 false (FaceTable.tail grid admitted face))]

theorem backWords_at (face : Faces grid) (direction : Fin 3) :
    MomentumStencil.tripleAt (backWords grid admitted face) direction =
      wordOfFin grid.cells (shift grid admitted direction false (FaceTable.tail grid admitted face)) := by
  fin_cases direction <;> rfl

def expectedSites (face : Faces grid) : StressForceSites3 where
  component := wordOfFin 3#usize (FaceTable.decode grid admitted face).1
  tail := wordOfFin grid.cells (FaceTable.tail grid admitted face)
  head := wordOfFin grid.cells (FaceTable.head grid admitted face)
  back := backWords grid admitted face

theorem force_sites_out_of_range (face : Usize) (outside : grid.faces.val ≤ face.val) :
    force_sites grid face = ok none := by
  have ge : face ≥ grid.faces := (UScalar.le_equiv _ _).mpr outside
  simp only [force_sites, Layout3.face_count, bind_tc_ok, ge, ite_true]

private theorem selected_axis (position : Fin 3) :
    (if wordOfFin 3#usize position = 0#usize then ok Axis3.X
      else if wordOfFin 3#usize position = 1#usize then ok Axis3.Y else ok Axis3.Z) =
      ok (axisOf position) := by
  fin_cases position
  · change (if 0#usize = 0#usize then ok Axis3.X
      else if 0#usize = 1#usize then ok Axis3.Y else ok Axis3.Z) = ok Axis3.X
    simp only [ite_true]
  · have different : (1#usize : Usize) ≠ 0#usize := by scalar_tac
    change (if 1#usize = 0#usize then ok Axis3.X
      else if 1#usize = 1#usize then ok Axis3.Y else ok Axis3.Z) = ok Axis3.Y
    simp only [different, ite_false, ite_true]
  · have dz : (2#usize : Usize) ≠ 0#usize := by scalar_tac
    have do' : (2#usize : Usize) ≠ 1#usize := by scalar_tac
    change (if 2#usize = 0#usize then ok Axis3.X
      else if 2#usize = 1#usize then ok Axis3.Y else ok Axis3.Z) = ok Axis3.Z
    simp only [dz, do', ite_false]

theorem force_sites_source (face : Faces grid) :
    force_sites grid (wordOfFin grid.faces face) = ok (some (expectedSites grid admitted face)) := by
  have nonzero : grid.cells.val ≠ 0 := (cells_positive grid admitted).ne'
  obtain ⟨position, divided, position_value⟩ := spec_imp_exists
    (Usize.div_spec (x := wordOfFin grid.faces face) (y := grid.cells) nonzero)
  obtain ⟨cell, remainder, cell_value⟩ := spec_imp_exists
    (Usize.rem_spec (x := wordOfFin grid.faces face) (y := grid.cells) nonzero)
  have position_same : position = wordOfFin 3#usize (FaceTable.decode grid admitted face).1 := by
    apply UScalar.eq_of_val_eq
    simpa only [wordOfFin_val, FaceTable.decode] using position_value
  have cell_same : cell = wordOfFin grid.cells (FaceTable.tail grid admitted face) := by
    apply UScalar.eq_of_val_eq
    simpa only [wordOfFin_val, FaceTable.tail, FaceTable.decode] using cell_value
  rw [position_same] at divided
  rw [cell_same] at remainder
  have inside : ¬wordOfFin grid.faces face ≥ grid.faces := by
    simpa only [UScalar.le_equiv, wordOfFin_val] using Nat.not_le.mpr face.isLt
  have head := FaceTable.head_source grid admitted face
  have xb := shift_source grid admitted 0 false (FaceTable.tail grid admitted face)
  have yb := shift_source grid admitted 1 false (FaceTable.tail grid admitted face)
  have zb := shift_source grid admitted 2 false (FaceTable.tail grid admitted face)
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.X false =
    ok (some (wordOfFin grid.cells (shift grid admitted 0 false (FaceTable.tail grid admitted face)))) at xb
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.Y false =
    ok (some (wordOfFin grid.cells (shift grid admitted 1 false (FaceTable.tail grid admitted face)))) at yb
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.Z false =
    ok (some (wordOfFin grid.cells (shift grid admitted 2 false (FaceTable.tail grid admitted face)))) at zb
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face))
    (axisOf (FaceTable.decode grid admitted face).1) true =
      ok (some (wordOfFin grid.cells (FaceTable.head grid admitted face))) at head
  simp only [force_sites, Layout3.face_count, Layout3.impl.cells, bind_tc_ok, inside, ite_false,
    divided, remainder, selected_axis, head, xb, yb, zb, expectedSites, backWords]

include admitted in
theorem force_sites_refusal_iff (face : Usize) :
    force_sites grid face = ok none ↔ grid.faces.val ≤ face.val := by
  constructor
  · intro refused
    by_contra outside
    let typed : Faces grid := ⟨face.val, by omega⟩
    have same : wordOfFin grid.faces typed = face := by
      apply UScalar.eq_of_val_eq
      simp only [wordOfFin_val]
      rfl
    have called := force_sites_source grid admitted typed
    rw [same, refused] at called
    cases called
  · exact force_sites_out_of_range grid face

theorem sites_getters (sites : StressForceSites3) :
    StressForceSites3.impl.component sites = ok sites.component ∧
      StressForceSites3.impl.tail sites = ok sites.tail ∧
      StressForceSites3.impl.head sites = ok sites.head ∧
      StressForceSites3.impl.back sites = ok sites.back := ⟨rfl, rfl, rfl, rfl⟩

theorem sites_bounds (face : Faces grid) :
    (expectedSites grid admitted face).component.val < 3 ∧
      (expectedSites grid admitted face).tail.val < grid.cells.val ∧
      (expectedSites grid admitted face).head.val < grid.cells.val ∧
      ∀ direction : Fin 3,
        (MomentumStencil.tripleAt (expectedSites grid admitted face).back direction).val < grid.cells.val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [expectedSites, wordOfFin_val] using (FaceTable.decode grid admitted face).1.isLt
  · simpa only [expectedSites, wordOfFin_val] using (FaceTable.tail grid admitted face).isLt
  · simpa only [expectedSites, wordOfFin_val] using (FaceTable.head grid admitted face).isLt
  · intro direction
    simpa only [expectedSites, backWords_at, wordOfFin_val] using
      (shift grid admitted direction false (FaceTable.tail grid admitted face)).isLt

theorem successful_sites (face : Usize) (sites : StressForceSites3)
    (actual : force_sites grid face = ok (some sites)) :
    ∃ typed : Faces grid, face = wordOfFin grid.faces typed ∧ sites = expectedSites grid admitted typed := by
  have inside : face.val < grid.faces.val := by
    by_contra outside
    rw [force_sites_out_of_range grid face (by omega)] at actual
    cases actual
  let typed : Faces grid := ⟨face.val, inside⟩
  have same : face = wordOfFin grid.faces typed := by
    apply UScalar.eq_of_val_eq
    simp only [wordOfFin_val]
    rfl
  have called := force_sites_source grid admitted typed
  rw [← same, actual] at called
  exact ⟨typed, same, Option.some.inj (Result.ok.inj called)⟩

/-- No default pair: selection is from a proved successful actual source call. -/
def pair (cell : Cells grid) (component direction : Fin 3) (forward : Bool) : StressDifference3 :=
  Classical.choose (show ∃ value, velocity_pair grid (wordOfFin grid.cells cell)
    (axisOf component) (axisOf direction) forward = ok (some value) from
    ⟨_, velocity_pair_source grid admitted cell component direction forward⟩)

theorem pair_source (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    velocity_pair grid (wordOfFin grid.cells cell) (axisOf component) (axisOf direction) forward =
      ok (some (pair grid admitted cell component direction forward)) :=
  Classical.choose_spec (show ∃ value, velocity_pair grid (wordOfFin grid.cells cell)
    (axisOf component) (axisOf direction) forward = ok (some value) from
    ⟨_, velocity_pair_source grid admitted cell component direction forward⟩)

theorem pair_eq (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    pair grid admitted cell component direction forward = expectedPair grid admitted cell component direction forward :=
  Option.some.inj (Result.ok.inj ((pair_source grid admitted cell component direction forward).symm.trans
    (velocity_pair_source grid admitted cell component direction forward)))

def positiveIndex (cell : Cells grid) (component direction : Fin 3) (forward : Bool) : Faces grid :=
  ⟨(pair grid admitted cell component direction forward).positive.val, by
    rw [pair_eq]; exact (pair_bounds grid admitted cell component direction forward).1⟩

def negativeIndex (cell : Cells grid) (component direction : Fin 3) (forward : Bool) : Faces grid :=
  ⟨(pair grid admitted cell component direction forward).negative.val, by
    rw [pair_eq]; exact (pair_bounds grid admitted cell component direction forward).2⟩

theorem positiveIndex_eq (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    positiveIndex grid admitted cell component direction forward = positiveFace grid admitted cell component direction forward := by
  apply Fin.ext
  simp only [positiveIndex, pair_eq, expectedPair, wordOfFin_val]

theorem negativeIndex_eq (cell : Cells grid) (component direction : Fin 3) (forward : Bool) :
    negativeIndex grid admitted cell component direction forward = negativeFace grid admitted cell component direction forward := by
  apply Fin.ext
  simp only [negativeIndex, pair_eq, expectedPair, wordOfFin_val]

def difference (u : Faces grid → ℝ) (cell : Cells grid) (component direction : Fin 3) (forward : Bool) : ℝ :=
  u (positiveIndex grid admitted cell component direction forward) -
    u (negativeIndex grid admitted cell component direction forward)

theorem difference_forward (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (cell : Cells grid) (component direction : Fin 3) :
    (s (axisOf direction) : ℝ) * difference grid admitted u cell component direction true =
      forward grid admitted s direction (faceValue grid admitted u component) cell := by
  simp only [difference, positiveIndex_eq, negativeIndex_eq, positiveFace, negativeFace,
    ite_true, forward, faceValue]

theorem difference_backward (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (cell : Cells grid) (component direction : Fin 3) :
    (s (axisOf direction) : ℝ) * difference grid admitted u cell component direction false =
      backward grid admitted s direction (faceValue grid admitted u component) cell := by
  simp only [difference, positiveIndex_eq, negativeIndex_eq, positiveFace, negativeFace,
    Bool.false_eq_true, ite_false, backward, faceValue]

def sourceNormal (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ)
    (component : Fin 3) (cell : Cells grid) : ℝ :=
  2 * nu * ((s (axisOf component) : ℝ) * difference grid admitted u cell component component false) - p cell

def sourceShear (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (first second : Fin 3) (cell : Cells grid) : ℝ :=
  nu * ((s (axisOf second) : ℝ) * difference grid admitted u cell first second true +
    (s (axisOf first) : ℝ) * difference grid admitted u cell second first true)

theorem sourceNormal_eq (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    sourceNormal grid admitted s nu u p = Navier.Grid3.StressFlux.normal grid admitted s nu u p := by
  funext component cell
  simp only [sourceNormal, difference_backward, Navier.Grid3.StressFlux.normal,
    Navier.Grid3.StressFlux.normalStrain]

theorem sourceShear_eq (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ) :
    sourceShear grid admitted s nu u = Navier.Grid3.StressFlux.shear grid admitted s nu u := by
  funext first second cell
  simp only [sourceShear, difference_forward, Navier.Grid3.StressFlux.shear,
    Navier.Grid3.StressFlux.shearStrain]

def sites (face : Faces grid) : StressForceSites3 :=
  Classical.choose (show ∃ value, force_sites grid (wordOfFin grid.faces face) = ok (some value) from
    ⟨_, force_sites_source grid admitted face⟩)

theorem sites_source (face : Faces grid) :
    force_sites grid (wordOfFin grid.faces face) = ok (some (sites grid admitted face)) :=
  Classical.choose_spec (show ∃ value, force_sites grid (wordOfFin grid.faces face) = ok (some value) from
    ⟨_, force_sites_source grid admitted face⟩)

theorem sites_eq (face : Faces grid) : sites grid admitted face = expectedSites grid admitted face :=
  Option.some.inj (Result.ok.inj ((sites_source grid admitted face).symm.trans (force_sites_source grid admitted face)))

def sitesComponent (face : Faces grid) : Fin 3 := ⟨(sites grid admitted face).component.val, by
  rw [sites_eq]; exact (sites_bounds grid admitted face).1⟩
def sitesTail (face : Faces grid) : Cells grid := ⟨(sites grid admitted face).tail.val, by
  rw [sites_eq]; exact (sites_bounds grid admitted face).2.1⟩
def sitesHead (face : Faces grid) : Cells grid := ⟨(sites grid admitted face).head.val, by
  rw [sites_eq]; exact (sites_bounds grid admitted face).2.2.1⟩
def sitesBack (face : Faces grid) (direction : Fin 3) : Cells grid :=
  ⟨(MomentumStencil.tripleAt (sites grid admitted face).back direction).val, by
    rw [sites_eq]; exact (sites_bounds grid admitted face).2.2.2 direction⟩

theorem sitesComponent_eq (face : Faces grid) : sitesComponent grid admitted face = (FaceTable.decode grid admitted face).1 := by
  apply Fin.ext
  simp only [sitesComponent, sites_eq, expectedSites, wordOfFin_val]
theorem sitesTail_eq (face : Faces grid) : sitesTail grid admitted face = FaceTable.tail grid admitted face := by
  apply Fin.ext
  simp only [sitesTail, sites_eq, expectedSites, wordOfFin_val]
theorem sitesHead_eq (face : Faces grid) : sitesHead grid admitted face = FaceTable.head grid admitted face := by
  apply Fin.ext
  simp only [sitesHead, sites_eq, expectedSites, wordOfFin_val]
theorem sitesBack_eq (face : Faces grid) (direction : Fin 3) :
    sitesBack grid admitted face direction = shift grid admitted direction false (FaceTable.tail grid admitted face) := by
  apply Fin.ext
  simp only [sitesBack, sites_eq, expectedSites, backWords_at, wordOfFin_val]

/-- Exact arithmetic at the source-selected normal/shear anchors. -/
def sourceForce (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ)
    (face : Faces grid) : ℝ :=
  let component := sitesComponent grid admitted face
  ∑ direction : Fin 3, if direction = component then
    (s (axisOf component) : ℝ) *
      (sourceNormal grid admitted s nu u p component (sitesHead grid admitted face) -
        sourceNormal grid admitted s nu u p component (sitesTail grid admitted face))
  else (s (axisOf direction) : ℝ) *
      (sourceShear grid admitted s nu u component direction (sitesTail grid admitted face) -
        sourceShear grid admitted s nu u component direction (sitesBack grid admitted face direction))

theorem sourceForce_eq (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ)
    (face : Faces grid) :
    sourceForce grid admitted s nu u p face = Navier.Grid3.StressFlux.force grid admitted s nu u p face := by
  simp only [sourceForce, sitesComponent_eq, sitesHead_eq, sitesTail_eq, sitesBack_eq,
    sourceNormal_eq, sourceShear_eq, Navier.Grid3.StressFlux.force,
    Navier.Grid3.StressFlux.forceComponent, forward, backward, FaceTable.head, FaceTable.axis,
    FaceTable.tail, shift]

theorem source_force_closure (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (face : Faces grid) :
    sourceForce grid admitted s nu u p face =
      ((Viscosity.model grid admitted rate).rhs u face - (FaceTable.model grid admitted s).gradient p face) +
      nu * (FaceTable.model grid admitted s).gradient (divergence grid admitted s u) face +
      Navier.Grid3.StressFlux.correction grid admitted s rate nu u face := by
  rw [sourceForce_eq]
  exact Navier.Grid3.StressFlux.force_closure grid admitted s rate nu u p face

def sourceStressPower (s : Axis3 → ℝ≥0) (nu volume : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ) : ℝ :=
  volume * ∑ face, u face * sourceForce grid admitted s nu u p face

theorem sourceStressPower_eq (s : Axis3 → ℝ≥0) (nu volume : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    sourceStressPower grid admitted s nu volume u p = Navier.Grid3.StressWork.stressPower grid admitted s nu volume u p := by
  simp only [sourceStressPower, sourceForce_eq, Navier.Grid3.StressWork.stressPower]

theorem source_work_identity (s : Axis3 → ℝ≥0) (nu volume : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    sourceStressPower grid admitted s nu volume u p =
      Navier.Grid3.StressWork.pressurePower grid admitted s volume u p -
      Navier.Grid3.StressWork.symmetricStrainDissipation grid admitted s nu volume u := by
  rw [sourceStressPower_eq]
  exact Navier.Grid3.StressWork.work_identity grid admitted s nu volume u p

theorem source_signed_work (s rate : Axis3 → ℝ≥0) (nu volume : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    sourceStressPower grid admitted s nu volume u p =
      Navier.Grid3.StressWork.pressurePower grid admitted s volume u p -
      Navier.Grid3.StressWork.solverDissipation grid admitted rate volume u -
      Navier.Grid3.StressWork.divergenceDissipation grid admitted s nu volume u -
      Navier.Grid3.StressWork.coefficientDissipation grid admitted s rate nu volume u := by
  rw [sourceStressPower_eq]
  exact Navier.Grid3.StressWork.signed_work_account grid admitted s rate nu volume u p

end
end Navier.Grid3Source.StressIncidence
