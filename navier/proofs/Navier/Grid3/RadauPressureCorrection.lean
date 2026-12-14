import Navier.Grid3.RadauEndpointDivergence
import Navier.Grid3.PressureDual

/-! The signed endpoint pressure residual from both exact returned Radau groups.
The reference pressure is compared using the same positive MAC pressure
operator, and the observation uses the existing exact cell-mean gauge. -/

namespace Navier.Grid3.RadauPressureCorrection

open Aeneas Aeneas.Std Result
open NavierArithmeticSource.reference.triple (Row evaluate)
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport RadauMomentumTransport RadauEndpointDivergence
open Navier.Semantics.PressureBounds (squareSum)
open Navier.Semantics.TransientStokes (dot)
open scoped NNReal

set_option autoImplicit false

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

private def endpointRhs (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid) : Faces grid → ℝ :=
  fun face => forces 1 face -
    CenteredMomentumTransport.transport grid admitted c (stages 1) face +
    (Viscosity.model grid admitted rate).rhs (stages 1) face +
    residual grid admitted c rate dt old stages forces pressures 1 face

/-- The two exact returned numerators carry the original tableau signs.
The endpoint force, transport, viscosity and momentum residual all use
the same stage as the pressure corrected below. -/
def returnedResidual (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid) (pRef : Cells grid → ℝ)
    (first last : Cells grid → Row) : Cells grid → ℝ :=
  fun cell => MomentumMeaning.returnedReal (first cell) + MomentumMeaning.returnedReal (last cell) -
    (2 * dt) * divergence grid admitted c (endpointRhs grid admitted c rate dt old stages
      forces pressures) cell -
    (2 * dt) * (model grid admitted c).laplacian pRef cell

/-- Binding every cell's original words and both successful evaluations gives
the residual of the candidate-minus-reference pressure for `L = -D∇`. -/
theorem returned_residual_eq (c rate : Axis3 → ℝ≥0) {dt : ℝ} (step : 0 < dt)
    (old : Faces grid → ℝ) (stages forces : Stages grid) (pressures : Pressures grid)
    (pRef : Cells grid → ℝ) (words : Cells grid → Words) (first last : Cells grid → Row)
    (capture : ∀ cell, CapturedFields grid admitted cell (words cell) c dt old stages)
    (firstCall : ∀ cell, evaluate (firstGroup (words cell)) = ok (.Ok (first cell)))
    (lastCall : ∀ cell, evaluate (lastGroup (words cell)) = ok (.Ok (last cell))) :
    returnedResidual grid admitted c rate dt old stages forces pressures pRef first last =
      (2 * dt) • (model grid admitted c).laplacian (pressures 1 - pRef) := by
  funext cell
  have groups := returned_sum_eq_endpoint grid admitted cell (words cell) c step old stages
    (capture cell) (first cell) (last cell) (firstCall cell) (lastCall cell)
  have compat := pressure_compatibility_inexact grid admitted c rate dt old stages forces pressures
    1 cell
  have laplace :
      divergence grid admitted c (derivative grid dt old stages 1) cell -
          divergence grid admitted c (endpointRhs grid admitted c rate dt old stages forces
            pressures) cell =
        (model grid admitted c).laplacian (pressures 1) cell := by
    unfold endpointRhs
    simpa only [MomentumTransport.divergence,
      Semantics.CartesianProjection.Model.laplacian, neg_sub] using
      (congrArg (fun value : ℝ => -value) compat).symm
  simp only [returnedResidual, groups, PressureKernel.laplacian_sub, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, ← mul_sub, laplace]

/-- A squared norm threshold certifies the signed correction around the
reference observation. Both the dual defect and residual use the exact
`2 * dt` scale, while the observations remove the exact cell mean. -/
theorem correction_radius (c rate : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    {dt : ℝ} (step : 0 < dt) (old : Faces grid → ℝ) (stages forces : Stages grid)
    (pressures : Pressures grid) (pRef row dual : Cells grid → ℝ)
    (words : Cells grid → Words) (first last : Cells grid → Row)
    (capture : ∀ cell, CapturedFields grid admitted cell (words cell) c dt old stages)
    (firstCall : ∀ cell, evaluate (firstGroup (words cell)) = ok (.Ok (first cell)))
    (lastCall : ∀ cell, evaluate (lastGroup (words cell)) = ok (.Ok (last cell)))
    {radius : ℝ} (nonnegative : 0 ≤ radius)
    (margin : squareSum (PressureDual.dualDefect admitted c (2 * dt) row dual) *
      squareSum (returnedResidual grid admitted c rate dt old stages forces pressures pRef
        first last) ≤ (2 * dt * PressureEstimate.chordGap grid c * radius) ^ 2) :
    |PressureDual.observe row (pressures 1) - PressureDual.observe row pRef -
      dot dual (returnedResidual grid admitted c rate dt old stages forces pressures pRef
        first last)| ≤ radius := by
  exact PressureDual.correction_radius admitted c positive (mul_pos (by norm_num) step) row dual
    (pressures 1) pRef _
    (returned_residual_eq grid admitted c rate step old stages forces pressures pRef words first
      last capture firstCall lastCall) nonnegative margin

end
end Navier.Grid3.RadauPressureCorrection

/-- info: 'Navier.Grid3.RadauPressureCorrection.returned_residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.RadauPressureCorrection.returned_residual_eq

/-- info: 'Navier.Grid3.RadauPressureCorrection.correction_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.RadauPressureCorrection.correction_radius
