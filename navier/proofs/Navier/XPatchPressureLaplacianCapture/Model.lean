import Navier.XPatchPressureLaplacianCapture.Stencil
import Navier.Grid3.Stencils
import Navier.RadauEndpointTermsCapture.Pressure

open Aeneas Aeneas.Std
open NavierXPatchPressureLaplacianCapture
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.Grid3.FaceTable
open Navier.Grid3 (AdmittedIntegerLayout)
open Navier.Semantics.CartesianProjection (Model)
open Navier.RadauEndpointTermsCapture (PressureInputs inverseValue)
open scoped NNReal

namespace Navier.XPatchPressureLaplacianCapture

open cartesian.grid3 (Axis3 Grid3)
open cartesian.stokes3.radau (PreparedRadauTransport3)

set_option autoImplicit false
set_option warningAsError true

/-- The signed rational stencil is the positive pressure Laplacian used by the
scaled-dual margin on the admitted periodic layout, after promoting its values
and coefficient squares to the reals. -/
theorem stencil_model (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (coefficient : Axis3 → ℚ) (inverse : Axis3 → ℝ≥0)
    (square : ∀ axis, (coefficient axis : ℝ) = (inverse axis : ℝ) ^ 2)
    (field : Cells grid.layout → ℚ) (cell : Cells grid.layout) :
    (stencil grid admitted coefficient field cell : ℝ) =
      (model grid.layout admitted inverse).laplacian (fun i => (field i : ℝ)) cell := by
  have back_then_front (component : Fin 3) :
      neighbor grid.layout admitted (axisOf component) true
        (neighbor grid.layout admitted (axisOf component) false cell) = cell := by
    simpa only [Bool.not_false] using
      neighbor_reverse grid.layout admitted (axisOf component) false cell
  rw [Model.laplacian, Navier.Grid3.Stencils.divergence_stencil]
  simp only [Navier.Grid3.Stencils.gradient_encode, back_then_front,
    Fin.sum_univ_three, stencil, contribution, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, square,
    show axisOf 0 = cartesian.grid3.Axis3.X from rfl,
    show axisOf 1 = cartesian.grid3.Axis3.Y from rfl,
    show axisOf 2 = cartesian.grid3.Axis3.Z from rfl]
  ring

/-- The retained endpoint-operator identity gives precisely the inverse used by
the established Radau pressure model. -/
theorem inverse_word_matches (prepared : PreparedRadauTransport3) (inputs : PressureInputs prepared)
    (axis : Axis3) :
    (rationalWord (inverseWord prepared.candidate.velocity.operator axis) : ℝ) =
      inverseValue prepared axis := by
  rw [inputs.endpointOperator]
  rfl

end Navier.XPatchPressureLaplacianCapture

/-- info: 'Navier.XPatchPressureLaplacianCapture.stencil_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureLaplacianCapture.stencil_model

/-- info: 'Navier.XPatchPressureLaplacianCapture.inverse_word_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureLaplacianCapture.inverse_word_matches
