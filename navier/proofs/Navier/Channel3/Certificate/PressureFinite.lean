import Navier.Channel3.Certificate.PressureEvaluation

/-! Closed source-codec fixtures with bounded finite reductions. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Navier.Channel3.Certificate.PressureFinite
open FaceTable SourceRegressions CenteredRegressionEvaluation PressureEvaluation
noncomputable section
local instance : DecidableEq Axis3 := by
  intro first second
  cases first <;> cases second <;> first | exact isTrue rfl | exact isFalse (by intro same; cases same)
def pressure (grid : ChannelLayout3) (cell : Nat) : ℚ :=
  ((cell % nx grid : Nat) : ℚ) + 2 * ((cell / nx grid % ny grid : Nat) : ℚ) + 3 * ((cell / nx grid / ny grid : Nat) : ℚ)

def source (grid : ChannelLayout3) (face : Nat) : ℚ :=
  match componentAt grid face with | .X => 7 | .Y => 0 | .Z => -11

def candidate (grid : ChannelLayout3) (face : Nat) : ℚ := source grid face - qGradient grid coefficients (pressure grid) face


def grid : ChannelLayout3 := ⟨triple 3#usize 2#usize 3#usize, 18#usize, 9#usize, 45#usize⟩
theorem admitted : AdmittedIntegerLayout grid := by
  apply admitted_of_counts
  all_goals norm_num [grid, triple, nx, ny, nz, component, Std.Array.make]

theorem constructor : ChannelLayout3.new grid.shape = ok (some grid) := by
  have shape_admitted : ShapeAdmitted grid.shape := by
    constructor
    all_goals norm_num [grid, triple, component, Std.Array.make, Usize.max, System.Platform.numBits_eq]
    all_goals scalar_tac
  obtain ⟨result, called, shape, counts⟩ := layout_new_spec grid.shape shape_admitted
  have same := integer_layout_unique result grid counts admitted shape
  simpa only [same] using called

theorem noncubic_samples :
    qGradient noncubicLayout coefficients (pressure noncubicLayout) 0 = 2 ∧
    qGradient noncubicLayout coefficients (pressure noncubicLayout) 2 = -4 ∧
    qGradient noncubicLayout coefficients (pressure noncubicLayout) 60 = 6 ∧
    qGradient noncubicLayout coefficients (pressure noncubicLayout) 105 = 15 ∧
    qGradient noncubicLayout coefficients (pressure noncubicLayout) 162 = -60 ∧
    qLaplacian noncubicLayout coefficients (pressure noncubicLayout) 0 = -405 ∧
    qFaceSquared noncubicLayout (qGradient noncubicLayout coefficients (pressure noncubicLayout)) = 56100 := by
  decide +kernel

theorem source_rows :
    ∀ cell : Cells grid, qDivergence grid coefficients (source grid) cell.val = 0 := by
  decide +kernel

theorem candidate_rows :
    ∀ cell : Cells grid, qDivergence grid coefficients (candidate grid) cell.val = qLaplacian grid coefficients (pressure grid) cell.val := by
  decide +kernel

theorem gradient_numbers :
    qFaceSquared grid (qGradient grid coefficients (pressure grid)) = 8568 ∧
    qFaceSquared grid (source grid) = 3060 ∧ qFaceSquared grid (candidate grid) = 11628 ∧
    qWork grid (source grid) (qGradient grid coefficients (pressure grid)) = 0 := by
  decide +kernel

theorem energy_numbers :
    qCellPair grid (pressure grid) (qLaplacian grid coefficients (pressure grid)) = 8568 ∧
    qCellSquared grid (qLaplacian grid coefficients (pressure grid)) = 615060 ∧
    (∑ cell ∈ range grid.cells.val, pressure grid cell) = 90 := by
  decide +kernel

def centeredPressure (cell : Nat) : ℚ := pressure grid cell - 5

theorem centered_numbers :
    (∀ face : Faces grid, qGradient grid coefficients centeredPressure face.val = qGradient grid coefficients (pressure grid) face.val) ∧
    (∑ cell ∈ range grid.cells.val, centeredPressure cell) = 0 ∧
    qCellPair grid centeredPressure (qLaplacian grid coefficients (pressure grid)) = 8568 := by
  decide +kernel

def anchorPressure (cell : Nat) : ℚ := if cell = 0 then 59 else -1

theorem anchor_numbers :
    (∑ cell ∈ range noncubicLayout.cells.val, anchorPressure cell) = 0 ∧
    qCellSquared noncubicLayout anchorPressure = 3540 ∧
    qCellSquared noncubicLayout (fun cell => anchorPressure cell - anchorPressure 0) = 212400 := by
  decide +kernel
def rowPressure (grid : ChannelLayout3) (cell : Nat) : ℚ := ((cell / nx grid % ny grid : Nat) : ℚ)

theorem thin_rows :
    (∀ face : Faces thinOne, qGradient thinOne coefficients (rowPressure thinOne) face.val = 0) ∧
    (∀ face : Faces thinTwo, qGradient thinTwo coefficients (rowPressure thinTwo) face.val = if componentAt thinTwo face.val = .Y then 3 else 0) ∧
    qLaplacian thinTwo coefficients (rowPressure thinTwo) 0 = -9 ∧
    qLaplacian thinTwo coefficients (rowPressure thinTwo) 3 = 9 ∧
    qFaceSquared thinTwo (qGradient thinTwo coefficients (rowPressure thinTwo)) = 135 := by
  decide +kernel

def zeroX : Axis3 → ℝ≥0 | .X => 0 | .Y => 3 | .Z => 5
def qZeroX : Axis3 → ℚ | .X => 0 | .Y => 3 | .Z => 5
def xPressure (grid : ChannelLayout3) (cell : Nat) : ℚ := ((cell % nx grid : Nat) : ℚ)
def zeroY : Axis3 → ℝ≥0 | .X => 2 | .Y => 0 | .Z => 5
def qZeroY : Axis3 → ℚ | .X => 2 | .Y => 0 | .Z => 5

theorem zero_coefficient_rows :
    (∀ face : Faces noncubicLayout, qGradient noncubicLayout qZeroX (xPressure noncubicLayout) face.val = 0) ∧
    xPressure noncubicLayout 0 = 0 ∧ xPressure noncubicLayout 1 = 1 ∧
    (∀ face : Faces thinTwo, qGradient thinTwo qZeroY (rowPressure thinTwo) face.val = 0) ∧
    rowPressure thinTwo 0 = 0 ∧ rowPressure thinTwo 3 = 1 := by
  decide +kernel

end
end Navier.Channel3.Certificate.PressureFinite
