import Navier.StretchingSource.Incidence

/-! Exact-real meaning of a common-cell velocity gradient and signed vortex
stretching on the periodic MAC grid. -/

namespace Navier.Grid3.VortexStretching

open Aeneas Aeneas.Std
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport PeriodicCurlHodge
open Navier.StretchingSource
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

def edgeAverage (first second : Fin 3) (f : Cells grid → ℝ) (cell : Cells grid) : ℝ :=
  let anchors := pairEdgeAnchors grid admitted cell first second
  (f anchors.here + f anchors.backDirection + f anchors.backComponent + f anchors.backBoth) / 4

theorem edgeAverage_commute (first second : Fin 3) (f : Cells grid → ℝ) (cell : Cells grid) :
    edgeAverage grid admitted first second f cell = edgeAverage grid admitted second first f cell := by
  simp only [edgeAverage, pairEdgeAnchors]
  rw [shift_commute grid admitted second false first false cell]
  ring

theorem edgeAverage_sub (first second : Fin 3) (f g : Cells grid → ℝ) (cell : Cells grid) :
    edgeAverage grid admitted first second (fun anchor => f anchor - g anchor) cell =
      edgeAverage grid admitted first second f cell - edgeAverage grid admitted first second g cell := by
  simp only [edgeAverage]
  ring

/-- The first index is the velocity component and the second is the
differentiation direction. Forward edge differences are centered by averaging
the four pair edges incident to the cell. -/
def centeredGradient (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component direction : Fin 3) (cell : Cells grid) : ℝ :=
  (s (axisOf direction) : ℝ) *
    if component = direction then
      Grid3Source.StressIncidence.difference grid admitted u cell component direction false
    else
      edgeAverage grid admitted component direction
        (fun anchor => Grid3Source.StressIncidence.difference grid admitted u anchor component direction true) cell

theorem centeredGradient_diagonal (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    centeredGradient grid admitted s u component component cell =
      backward grid admitted s component (faceValue grid admitted u component) cell := by
  simp only [centeredGradient, ite_true, Grid3Source.StressIncidence.difference_backward]

theorem centeredGradient_off_diagonal (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component direction : Fin 3) (cell : Cells grid) (different : component ≠ direction) :
    centeredGradient grid admitted s u component direction cell =
      edgeAverage grid admitted component direction
        (forward grid admitted s direction (faceValue grid admitted u component)) cell := by
  have atAnchor (anchor : Cells grid) :=
    (Grid3Source.StressIncidence.difference_forward grid admitted s u anchor component direction).symm
  simp only [centeredGradient, if_neg different, edgeAverage, atAnchor]
  ring

theorem trace_eq_divergence (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (cell : Cells grid) :
    (∑ component, centeredGradient grid admitted s u component component cell) =
      MomentumTransport.divergence grid admitted s u cell := by
  simp only [Fin.sum_univ_three, centeredGradient_diagonal, divergence_backward]

/-- Antisymmetric derivatives in the right-handed X, Y, Z convention. -/
def centeredCurl (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) (cell : Cells grid) : ℝ :=
  match component.val with
  | 0 => centeredGradient grid admitted s u 2 1 cell - centeredGradient grid admitted s u 1 2 cell
  | 1 => centeredGradient grid admitted s u 0 2 cell - centeredGradient grid admitted s u 2 0 cell
  | _ => centeredGradient grid admitted s u 1 0 cell - centeredGradient grid admitted s u 0 1 cell

private theorem centeredCurl_pair (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (first second : Fin 3) (cell : Cells grid) (different : first ≠ second) :
    centeredGradient grid admitted s u second first cell -
        centeredGradient grid admitted s u first second cell =
      edgeAverage grid admitted first second
        (fun anchor => forward grid admitted s first (faceValue grid admitted u second) anchor -
          forward grid admitted s second (faceValue grid admitted u first) anchor) cell := by
  rw [centeredGradient_off_diagonal grid admitted s u second first cell different.symm,
    centeredGradient_off_diagonal grid admitted s u first second cell different,
    edgeAverage_commute grid admitted second first, edgeAverage_sub]

theorem centeredCurl_eq_edgeAverage (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    centeredCurl grid admitted s u component cell =
      match component.val with
      | 0 => edgeAverage grid admitted 1 2 (curl grid admitted s u component) cell
      | 1 => edgeAverage grid admitted 2 0 (curl grid admitted s u component) cell
      | _ => edgeAverage grid admitted 0 1 (curl grid admitted s u component) cell := by
  fin_cases component
  · exact centeredCurl_pair grid admitted s u 1 2 cell (by decide)
  · exact centeredCurl_pair grid admitted s u 2 0 cell (by decide)
  · exact centeredCurl_pair grid admitted s u 0 1 cell (by decide)

def contraction (v : Fin 3 → ℝ) (gradient : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ component, ∑ direction, v component * gradient component direction * v direction

theorem contraction_symmetric (v : Fin 3 → ℝ) (gradient : Fin 3 → Fin 3 → ℝ) :
    contraction v gradient =
      contraction v (fun component direction => (gradient component direction +
        gradient direction component) / 2) := by
  simp only [contraction, Fin.sum_univ_three]
  ring

theorem contraction_eq_paired (v : Fin 3 → ℝ) (gradient : Fin 3 → Fin 3 → ℝ) :
    contraction v gradient =
      (∑ i, v i ^ 2 * gradient i i) +
        v 1 * v 2 * (gradient 1 2 + gradient 2 1) +
        v 2 * v 0 * (gradient 2 0 + gradient 0 2) +
        v 0 * v 1 * (gradient 0 1 + gradient 1 0) := by
  simp only [contraction, Fin.sum_univ_three]
  ring

def density (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (cell : Cells grid) : ℝ :=
  contraction (fun component => centeredCurl grid admitted s u component cell)
    (fun component direction => centeredGradient grid admitted s u component direction cell)

/-- The volume-weighted mean for uniform cells, in inverse seconds cubed. -/
def mean (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : ℝ :=
  (∑ cell, density grid admitted s u cell) / (grid.cells.val : ℝ)

/-- An XY velocity field invariant under Z shifts, with a constant Z velocity,
has zero stretching at every cell. -/
theorem planar_density_zero (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (vertical : ℝ) (spanwise : ∀ cell, faceValue grid admitted u 2 cell = vertical)
    (invariant : ∀ component : Fin 3, component ≠ 2 → ∀ cell,
      faceValue grid admitted u component (shift grid admitted 2 true cell) =
        faceValue grid admitted u component cell)
    (cell : Cells grid) : density grid admitted s u cell = 0 := by
  have zDiagonal : centeredGradient grid admitted s u 2 2 cell = 0 := by
    simp only [centeredGradient_diagonal, backward, spanwise, sub_self, mul_zero]
  have zComponent (direction : Fin 3) (horizontal : direction ≠ 2) :
      centeredGradient grid admitted s u 2 direction cell = 0 := by
    simp only [centeredGradient_off_diagonal _ _ _ _ _ _ _ horizontal.symm,
      edgeAverage, forward, spanwise, sub_self, mul_zero, add_zero, zero_div]
  have zDirection (component : Fin 3) (horizontal : component ≠ 2) :
      centeredGradient grid admitted s u component 2 cell = 0 := by
    simp only [centeredGradient_off_diagonal _ _ _ _ _ _ _ horizontal,
      edgeAverage, forward, invariant component horizontal, sub_self, mul_zero, add_zero, zero_div]
  have curlX : centeredCurl grid admitted s u 0 cell = 0 := by
    exact sub_eq_zero.mpr ((zComponent 1 (by decide)).trans (zDirection 1 (by decide)).symm)
  have curlY : centeredCurl grid admitted s u 1 cell = 0 := by
    exact sub_eq_zero.mpr ((zDirection 0 (by decide)).trans (zComponent 0 (by decide)).symm)
  simp only [density, contraction, Fin.sum_univ_three, curlX, curlY, zDiagonal,
    zero_mul, mul_zero, zero_add, add_zero]

theorem planar_mean_zero (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (vertical : ℝ) (spanwise : ∀ cell, faceValue grid admitted u 2 cell = vertical)
    (invariant : ∀ component : Fin 3, component ≠ 2 → ∀ cell,
      faceValue grid admitted u component (shift grid admitted 2 true cell) =
        faceValue grid admitted u component cell) : mean grid admitted s u = 0 := by
  simp only [mean, planar_density_zero grid admitted s u vertical spanwise invariant,
    Finset.sum_const_zero, zero_div]

end

end Navier.Grid3.VortexStretching
