import Navier.Grid3.Coordinates
import Navier.Grid3.CommutingStokes
import Navier.Semantics.CyclicPoincare
import Navier.Semantics.ProductPoincare
import Navier.Semantics.PressureBounds

/-!
Rational pressure coercivity and direct-residual error bounds for the actual
admitted source topology. Coefficients remain exact real inputs. Native word
decoding, arithmetic enclosure, resource admission and installation are separate.
-/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open Finset
open scoped NNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.PressureEstimate

open FaceTable
open Semantics PressureBounds

noncomputable section

def axisCount (grid : Layout3) (axis : Axis3) : ℕ :=
  match axis with
  | .X => nx grid
  | .Y => ny grid
  | .Z => nz grid

def axisChordGap (grid : Layout3) (c : Axis3 → ℝ≥0) (axis : Axis3) : ℝ :=
  16 * (c axis : ℝ) ^ 2 / (axisCount grid axis : ℝ) ^ 2

def chordGap (grid : Layout3) (c : Axis3 → ℝ≥0) : ℝ :=
  min (axisChordGap grid c .X) (min (axisChordGap grid c .Y) (axisChordGap grid c .Z))

theorem chordGap_positive (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c) :
    0 < chordGap grid c := by
  have axis_positive (axis : Axis3) : 0 < axisChordGap grid c axis := by
    have coefficient : 0 < (c axis : ℝ) := positive axis
    have count : 0 < axisCount grid axis := by
      cases axis <;> simp only [axisCount]
      · have := admitted.nx_min; omega
      · have := admitted.ny_min; omega
      · have := admitted.nz_min; omega
    unfold axisChordGap
    positivity
  exact lt_min (axis_positive .X) (lt_min (axis_positive .Y) (axis_positive .Z))

theorem chordGap_le_axis (grid : Layout3) (c : Axis3 → ℝ≥0) (axis : Axis3) :
    chordGap grid c ≤ (c axis : ℝ) ^ 2 * (16 / (axisCount grid axis : ℝ) ^ 2) := by
  have bound : chordGap grid c ≤ axisChordGap grid c axis := by
    cases axis with
    | X => exact min_le_left _ _
    | Y => exact (min_le_right _ _).trans (min_le_left _ _)
    | Z => exact (min_le_right _ _).trans (min_le_right _ _)
  simpa only [axisChordGap, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound

def productPressure (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (p : Cells grid → ℝ) : Fin (nx grid) → Fin (ny grid) → Fin (nz grid) → ℝ :=
  fun x y z => p (Coordinates.flatten grid admitted (x, y, z))

theorem product_mean (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (p : Cells grid → ℝ) :
    ProductPoincare.globalMean (productPressure grid admitted p) = mean p := by
  simp only [ProductPoincare.globalMean, productPressure, mean,
    Coordinates.cell_sum grid admitted p, admitted.cells_exact, Nat.cast_mul]

theorem gradient_energy_product (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) :
    (∑ f, (FaceTable.model grid admitted c).gradient p f ^ 2) =
      ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid),
        ((c .X : ℝ) ^ 2 * (productPressure grid admitted p (finRotate (nx grid) x) y z -
            productPressure grid admitted p x y z) ^ 2 +
          (c .Y : ℝ) ^ 2 * (productPressure grid admitted p x (finRotate (ny grid) y) z -
            productPressure grid admitted p x y z) ^ 2 +
          (c .Z : ℝ) ^ 2 * (productPressure grid admitted p x y (finRotate (nz grid) z) -
            productPressure grid admitted p x y z) ^ 2) := by
  rw [Stencils.face_sum grid admitted]
  simp_rw [Stencils.gradient_encode, mul_pow]
  rw [Fin.sum_univ_three]
  rw [show axisOf (0 : Fin 3) = .X from axisOf_position .X,
    show axisOf (1 : Fin 3) = .Y from axisOf_position .Y,
    show axisOf (2 : Fin 3) = .Z from axisOf_position .Z]
  simp_rw [Coordinates.cell_sum grid admitted]
  simp only [Coordinates.neighbor_flatten, Coordinates.next, productPressure,
    sum_add_distrib]

theorem centered_coercivity (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (p : Cells grid → ℝ) :
    chordGap grid c * squareSum (centered p) ≤
      ∑ f, (FaceTable.model grid admitted c).gradient p f ^ 2 := by
  have px : 0 < nx grid := by have := admitted.nx_min; omega
  have py : 0 < ny grid := by have := admitted.ny_min; omega
  have pz : 0 < nz grid := by have := admitted.nz_min; omega
  letI : NeZero (nx grid) := ⟨Nat.ne_of_gt px⟩
  letI : NeZero (ny grid) := ⟨Nat.ne_of_gt py⟩
  letI : NeZero (nz grid) := ⟨Nat.ne_of_gt pz⟩
  have lineX (q : Fin (nx grid) → ℝ) : (16 / (nx grid : ℝ) ^ 2) *
      ProductPoincare.variance q ≤ ProductPoincare.edgeEnergy (finRotate (nx grid)) q := by
    simpa only [ProductPoincare.variance, ProductPoincare.mean,
      ProductPoincare.edgeEnergy, Fintype.card_fin] using CyclicPoincare.poincare q
  have lineY (q : Fin (ny grid) → ℝ) : (16 / (ny grid : ℝ) ^ 2) *
      ProductPoincare.variance q ≤ ProductPoincare.edgeEnergy (finRotate (ny grid)) q := by
    simpa only [ProductPoincare.variance, ProductPoincare.mean,
      ProductPoincare.edgeEnergy, Fintype.card_fin] using CyclicPoincare.poincare q
  have lineZ (q : Fin (nz grid) → ℝ) : (16 / (nz grid : ℝ) ^ 2) *
      ProductPoincare.variance q ≤ ProductPoincare.edgeEnergy (finRotate (nz grid)) q := by
    simpa only [ProductPoincare.variance, ProductPoincare.mean,
      ProductPoincare.edgeEnergy, Fintype.card_fin] using CyclicPoincare.poincare q
  have bound := ProductPoincare.weighted_three_factor (nx grid) (ny grid) (nz grid) px py pz
    (finRotate (nx grid)) (finRotate (ny grid)) (finRotate (nz grid)) (chordGap grid c)
    ((c .X : ℝ) ^ 2) ((c .Y : ℝ) ^ 2) ((c .Z : ℝ) ^ 2)
    (16 / (nx grid : ℝ) ^ 2) (16 / (ny grid : ℝ) ^ 2) (16 / (nz grid : ℝ) ^ 2)
    (le_of_lt (chordGap_positive grid admitted c positive))
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (chordGap_le_axis grid c .X) (chordGap_le_axis grid c .Y) (chordGap_le_axis grid c .Z)
    lineX lineY lineZ (productPressure grid admitted p)
  rw [product_mean, ← gradient_energy_product] at bound
  simpa only [squareSum, centered, Coordinates.cell_sum grid admitted,
    productPressure] using bound

/-- Concrete discharge of the dimension-independent inverse estimate premise. -/
theorem mean_zero_coercivity (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c) :
    MeanZeroCoercivity (FaceTable.model grid admitted c) (chordGap grid c) := by
  intro p zero_total
  have centered_same : centered p = p := by
    funext cell
    simp only [centered, mean, zero_total, zero_div, sub_zero]
  simpa only [centered_same] using centered_coercivity grid admitted c positive p

theorem constructor_to_pressure_coercivity (shape : Triple) (shape_admitted : ShapeAdmitted shape)
    (c : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c) :
    ∃ grid : Layout3, ∃ admitted : AdmittedIntegerLayout grid,
      Layout3.new shape = ok (some grid) ∧ grid.shape = shape ∧
      0 < chordGap grid c ∧ MeanZeroCoercivity (FaceTable.model grid admitted c) (chordGap grid c) := by
  obtain ⟨grid, called, shape_same, admitted⟩ := layout_new_spec shape shape_admitted
  exact ⟨grid, admitted, called, shape_same, chordGap_positive grid admitted c positive,
    mean_zero_coercivity grid admitted c positive⟩

theorem noncubic_anisotropic_chord_gap :
    chordGap noncubicLayout PressureKernel.noncubicAnisotropicCoefficients = 16 / 9 := by
  norm_num [chordGap, axisChordGap, axisCount, PressureKernel.noncubicAnisotropicCoefficients,
    noncubicLayout, nx, ny, nz, component, Std.Array.make]

theorem direct_pressure_centered_error_sq (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (k : ℝ) (time_positive : 0 < k) (old force : Faces grid → ℝ)
    (exact : Stokes.Pair grid) (solved : Stokes.Solved grid admitted c rate k old force exact)
    (q : Cells grid → ℝ) :
    (k * chordGap grid c) ^ 2 * squareSum (centered (q - exact.2)) ≤
      squareSum (PeriodicStokesResidual.directPressureResidual
        (FaceTable.model grid admitted c) k old force q) := by
  exact scaled_laplacian_inverse_sq (cells_positive grid admitted) (FaceTable.model grid admitted c)
    (chordGap grid c) (chordGap_positive grid admitted c positive)
    (mean_zero_coercivity grid admitted c positive) k (q - exact.2) _
    (CommutingStokes.directPressureResidual_error grid admitted c rate k
      (ne_of_gt time_positive) old force exact solved q)

theorem direct_pressure_anchored_error_sq (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (k : ℝ) (time_positive : 0 < k) (old force : Faces grid → ℝ)
    (exact : Stokes.Pair grid) (solved : Stokes.Solved grid admitted c rate k old force exact)
    (q : Cells grid → ℝ) (anchored : q (PressureKernel.cell0 grid admitted) = 0) :
    (k * chordGap grid c) ^ 2 * squareSum (q - exact.2) ≤
      grid.cells.val * squareSum (PeriodicStokesResidual.directPressureResidual
        (FaceTable.model grid admitted c) k old force q) := by
  exact anchored_scaled_laplacian_inverse_sq (cells_positive grid admitted)
    (FaceTable.model grid admitted c) (chordGap grid c) (chordGap_positive grid admitted c positive)
    (mean_zero_coercivity grid admitted c positive) k (q - exact.2) _
    (CommutingStokes.directPressureResidual_error grid admitted c rate k
      (ne_of_gt time_positive) old force exact solved q)
    (PressureKernel.cell0 grid admitted) (by simp [Pi.sub_apply, anchored, solved.2.2])

theorem direct_pressure_pointwise_error_sq (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (k : ℝ) (time_positive : 0 < k) (old force : Faces grid → ℝ)
    (exact : Stokes.Pair grid) (solved : Stokes.Solved grid admitted c rate k old force exact)
    (q : Cells grid → ℝ) (anchored : q (PressureKernel.cell0 grid admitted) = 0)
    (cell : Cells grid) :
    (k * chordGap grid c) ^ 2 * (q cell - exact.2 cell) ^ 2 ≤
      2 * squareSum (PeriodicStokesResidual.directPressureResidual
        (FaceTable.model grid admitted c) k old force q) := by
  exact pointwise_scaled_laplacian_inverse_sq (cells_positive grid admitted)
    (FaceTable.model grid admitted c) (chordGap grid c) (chordGap_positive grid admitted c positive)
    (mean_zero_coercivity grid admitted c positive) k (q - exact.2) _
    (CommutingStokes.directPressureResidual_error grid admitted c rate k
      (ne_of_gt time_positive) old force exact solved q)
    (PressureKernel.cell0 grid admitted) (by simp [Pi.sub_apply, anchored, solved.2.2]) cell

end
end Navier.Grid3.PressureEstimate

/-- info: 'Navier.Grid3.PressureEstimate.chordGap_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.chordGap_positive

/-- info: 'Navier.Grid3.PressureEstimate.chordGap_le_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.chordGap_le_axis

/-- info: 'Navier.Grid3.PressureEstimate.gradient_energy_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.gradient_energy_product

/-- info: 'Navier.Grid3.PressureEstimate.product_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.product_mean

/-- info: 'Navier.Grid3.PressureEstimate.centered_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.centered_coercivity

/-- info: 'Navier.Grid3.PressureEstimate.mean_zero_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.mean_zero_coercivity

/-- info: 'Navier.Grid3.PressureEstimate.constructor_to_pressure_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.constructor_to_pressure_coercivity

/-- info: 'Navier.Grid3.PressureEstimate.noncubic_anisotropic_chord_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.noncubic_anisotropic_chord_gap

/-- info: 'Navier.Grid3.PressureEstimate.direct_pressure_centered_error_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.direct_pressure_centered_error_sq

/-- info: 'Navier.Grid3.PressureEstimate.direct_pressure_anchored_error_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.direct_pressure_anchored_error_sq

/-- info: 'Navier.Grid3.PressureEstimate.direct_pressure_pointwise_error_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.PressureEstimate.direct_pressure_pointwise_error_sq
