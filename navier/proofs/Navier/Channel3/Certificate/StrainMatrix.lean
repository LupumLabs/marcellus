import Navier.Channel3.Certificate.Strain

/-! Symmetric coefficients assembled from actual selected links and cuts. -/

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

abbrev Coefficients (grid : ChannelLayout3) := Faces grid → Faces grid → ℝ

def unitRow (grid : ChannelLayout3) (face index : Faces grid) : ℝ := if index = face then 1 else 0

def averageRow (grid : ChannelLayout3) (first second index : Faces grid) : ℝ :=
  (unitRow grid first index + unitRow grid second index) / 2

def quadratic (grid : ChannelLayout3) (matrix : Coefficients grid) (e : Faces grid → ℝ) : ℝ :=
  ∑ row, ∑ column, e row * matrix row column * e column

def linkMatrix (grid : ChannelLayout3) (x : Faces grid → ℝ) : Boundary grid → Coefficients grid
  | .interior minus plus first second => fun row column =>
      (x plus - x minus) / 2 *
        (averageRow grid first second row * averageRow grid minus plus column +
          averageRow grid minus plus row * averageRow grid first second column)
  | _ => 0

def cutMatrix (grid : ChannelLayout3) (x : Faces grid → ℝ) : Boundary grid → Coefficients grid
  | .normalCut _ face => fun row column => x face / 4 * (unitRow grid face row * unitRow grid face column)
  | _ => 0

def strainMatrix (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) : Coefficients grid := fun row column =>
  (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
    linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true) row column) +
  (c .Y : ℝ) * (∑ origin, cutMatrix grid x (selected grid admitted origin .Y false) row column) -
  (c .Y : ℝ) * (∑ origin, cutMatrix grid x (selected grid admitted origin .Y true) row column)

theorem quadratic_add (grid : ChannelLayout3) (first second : Coefficients grid) (e : Faces grid → ℝ) :
    quadratic grid (first + second) e = quadratic grid first e + quadratic grid second e := by
  simp only [quadratic, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem quadratic_sub (grid : ChannelLayout3) (first second : Coefficients grid) (e : Faces grid → ℝ) :
    quadratic grid (first - second) e = quadratic grid first e - quadratic grid second e := by
  simp only [quadratic, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem quadratic_smul (grid : ChannelLayout3) (scalar : ℝ) (matrix : Coefficients grid) (e : Faces grid → ℝ) :
    quadratic grid (scalar • matrix) e = scalar * quadratic grid matrix e := by
  simp only [quadratic, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro row _
  apply sum_congr rfl
  intro column _
  ring

theorem quadratic_sum (grid : ChannelLayout3) {ι : Type*} (set : Finset ι)
    (matrix : ι → Coefficients grid) (e : Faces grid → ℝ) :
    quadratic grid (∑ index ∈ set, matrix index) e = ∑ index ∈ set, quadratic grid (matrix index) e := by
  classical
  induction set using Finset.induction_on with
  | empty => simp [quadratic]
  | @insert index set missing ih => simp only [sum_insert missing, quadratic_add, ih]

theorem quadratic_outer (grid : ChannelLayout3) (first second e : Faces grid → ℝ) :
    quadratic grid (fun row column => first row * second column) e =
      (∑ row, e row * first row) * (∑ column, second column * e column) := by
  rw [quadratic, Finset.sum_mul]
  apply sum_congr rfl
  intro row _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro column _
  ring

theorem unit_pair (grid : ChannelLayout3) (face : Faces grid) (e : Faces grid → ℝ) :
    (∑ index, e index * unitRow grid face index) = e face := by
  classical
  simp [unitRow]

theorem average_pair (grid : ChannelLayout3) (first second : Faces grid) (e : Faces grid → ℝ) :
    (∑ index, e index * averageRow grid first second index) = (e first + e second) / 2 := by
  simp only [averageRow, ← mul_div_assoc, mul_add]
  rw [← Finset.sum_div, sum_add_distrib]
  simp only [unit_pair]

theorem quadratic_link (grid : ChannelLayout3) (x e : Faces grid → ℝ) (boundary : Boundary grid) :
    quadratic grid (linkMatrix grid x boundary) e = edgeForm grid x e boundary := by
  cases boundary with
  | interior minus plus first second =>
    change quadratic grid (((x plus - x minus) / 2) •
      ((fun row column => averageRow grid first second row * averageRow grid minus plus column) +
       (fun row column => averageRow grid minus plus row * averageRow grid first second column))) e = _
    rw [quadratic_smul, quadratic_add, quadratic_outer, quadratic_outer]
    simp_rw [mul_comm (averageRow grid _ _ _) (e _)]
    simp only [average_pair]
    simp only [edgeForm, flux]
    ring
  | normalCut tag face => simp [linkMatrix, edgeForm, quadratic]
  | closedWall tag => simp [linkMatrix, edgeForm, quadratic]

theorem quadratic_cut (grid : ChannelLayout3) (x e : Faces grid → ℝ) (boundary : Boundary grid) :
    quadratic grid (cutMatrix grid x boundary) e = cutForm grid x e boundary := by
  cases boundary with
  | normalCut tag face =>
    change quadratic grid ((x face / 4) • (fun row column => unitRow grid face row * unitRow grid face column)) e = _
    rw [quadratic_smul, quadratic_outer]
    simp_rw [mul_comm (unitRow grid _ _) (e _)]
    simp only [unit_pair]
    simp only [cutForm, cutFlux]
    ring
  | interior minus plus first second => simp [cutMatrix, cutForm, quadratic]
  | closedWall tag => simp [cutMatrix, cutForm, quadratic]

theorem strain_matrix_symmetric (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) (row column : Faces grid) :
    strainMatrix grid admitted c x row column = strainMatrix grid admitted c x column row := by
  have link (boundary : Boundary grid) : linkMatrix grid x boundary row column = linkMatrix grid x boundary column row := by
    cases boundary <;> simp only [linkMatrix, Pi.zero_apply]
    ring
  have cut (boundary : Boundary grid) : cutMatrix grid x boundary row column = cutMatrix grid x boundary column row := by
    cases boundary <;> simp only [cutMatrix, Pi.zero_apply]
    ring
  simp only [strainMatrix, link, cut]

theorem strain_matrix_form (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) :
    quadratic grid (strainMatrix grid admitted c x) e = H grid admitted c x e := by
  let links : Coefficients grid := ∑ direction : Fin 3, ∑ origin : Faces grid,
    (c (SourceBridge.axisOf direction) : ℝ) • linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true)
  let lower : Coefficients grid := (c .Y : ℝ) • ∑ origin : Faces grid, cutMatrix grid x (selected grid admitted origin .Y false)
  let upper : Coefficients grid := (c .Y : ℝ) • ∑ origin : Faces grid, cutMatrix grid x (selected grid admitted origin .Y true)
  have assembled : strainMatrix grid admitted c x = links + lower - upper := by
    funext row column
    simp only [strainMatrix, links, lower, upper, Pi.sub_apply, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [assembled, quadratic_sub, quadratic_add]
  simp only [links, lower, upper, quadratic_sum, quadratic_smul, quadratic_link, quadratic_cut]
  exact (H_source grid admitted c x e).symm

end
end Navier.Channel3.Certificate
