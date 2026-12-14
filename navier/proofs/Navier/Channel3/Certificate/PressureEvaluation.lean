import Navier.Channel3.CenteredRegressions

/-! Independent rational source rows, thin graph controls and a manufactured
orthogonal split. Closed values are kernel reductions of source codec views. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.PressureEvaluation

open FaceTable SourceRegressions CenteredRegressionEvaluation
noncomputable section

abbrev spacings := CenteredSourceRegressions.spacings
abbrev coefficients := CenteredSourceRegressions.coefficients

theorem coefficients_exact (direction : Axis3) : (spacings direction : ℝ) = (coefficients direction : ℝ) :=
  CenteredSourceRegressions.coefficients_exact direction

def pressureLift (grid : ChannelLayout3) (q : Nat → ℚ) : Cells grid → ℝ := fun cell => q cell.val

def qGradient (grid : ChannelLayout3) (c : Axis3 → ℚ) (q : Nat → ℚ) (face : Nat) : ℚ :=
  c (componentAt grid face) * (q (headAt grid face) - q (tailAt grid face))

def qLaplacian (grid : ChannelLayout3) (c : Axis3 → ℚ) (q : Nat → ℚ) (cell : Nat) : ℚ :=
  -qDivergence grid c (qGradient grid c q) cell

def qFaceSquared (grid : ChannelLayout3) (u : Nat → ℚ) : ℚ := ∑ face ∈ range grid.faces.val, u face ^ 2
def qCellSquared (grid : ChannelLayout3) (q : Nat → ℚ) : ℚ := ∑ cell ∈ range grid.cells.val, q cell ^ 2
def qCellPair (grid : ChannelLayout3) (q r : Nat → ℚ) : ℚ := ∑ cell ∈ range grid.cells.val, q cell * r cell

theorem gradient_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (words : Axis3 → ℚ) (same : ∀ direction, (c direction : ℝ) = (words direction : ℝ))
    (q : Nat → ℚ) (face : Faces grid) : (FaceTable.model grid admitted c).gradient (pressureLift grid q) face =
      (qGradient grid words q face.val : ℝ) := by
  have blocks := block_description grid admitted face
  simp only [Semantics.CartesianProjection.Model.gradient, FaceTable.model, pressureLift, qGradient,
    blocks.1, blocks.2, head_description grid admitted face, same, Rat.cast_mul, Rat.cast_sub]

theorem laplacian_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (words : Axis3 → ℚ) (same : ∀ direction, (c direction : ℝ) = (words direction : ℝ))
    (q : Nat → ℚ) (cell : Cells grid) : (FaceTable.model grid admitted c).laplacian (pressureLift grid q) cell =
      (qLaplacian grid words q cell.val : ℝ) := by
  have grad : (FaceTable.model grid admitted c).gradient (pressureLift grid q) = lift grid (qGradient grid words q) :=
    funext (gradient_cast grid admitted c words same q)
  rw [Semantics.CartesianProjection.Model.laplacian, grad, divergence_cast grid admitted c words same]
  exact (Rat.cast_neg _).symm

theorem face_squared_cast (grid : ChannelLayout3) (u : Nat → ℚ) :
    (∑ face : Faces grid, CenteredRegressionEvaluation.lift grid u face ^ 2) = (qFaceSquared grid u : ℝ) := by
  rw [qFaceSquared, ← Fin.sum_univ_eq_sum_range]
  simp only [CenteredRegressionEvaluation.lift, Rat.cast_sum, Rat.cast_pow]

theorem pair_cast (grid : ChannelLayout3) (u v : Nat → ℚ) :
    (∑ face : Faces grid, CenteredRegressionEvaluation.lift grid u face * CenteredRegressionEvaluation.lift grid v face) = (qWork grid u v : ℝ) := by
  rw [qWork, ← Fin.sum_univ_eq_sum_range]
  simp only [CenteredRegressionEvaluation.lift, Rat.cast_sum, Rat.cast_mul]

theorem cell_squared_cast (grid : ChannelLayout3) (q : Nat → ℚ) :
    (∑ cell : Cells grid, pressureLift grid q cell ^ 2) = (qCellSquared grid q : ℝ) := by
  rw [qCellSquared, ← Fin.sum_univ_eq_sum_range]
  simp only [pressureLift, Rat.cast_sum, Rat.cast_pow]

theorem cell_pair_cast (grid : ChannelLayout3) (q r : Nat → ℚ) :
    (∑ cell : Cells grid, pressureLift grid q cell * pressureLift grid r cell) = (qCellPair grid q r : ℝ) := by
  rw [qCellPair, ← Fin.sum_univ_eq_sum_range]
  simp only [pressureLift, Rat.cast_sum, Rat.cast_mul]

end
end Navier.Channel3.Certificate.PressureEvaluation
