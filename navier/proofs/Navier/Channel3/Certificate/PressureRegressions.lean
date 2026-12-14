import Navier.Channel3.Certificate.Projection
import Navier.Channel3.Certificate.PressureFinite

/-! Actual-source pressure rows and an independently evaluated orthogonal split.
Only inverse identification uses the abstract mean-zero equivalence. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.PressureRegressions
open FaceTable SourceRegressions CenteredRegressionEvaluation PressureEvaluation PressureFinite
noncomputable section

theorem spacings_positive : PressureGraph.Positive spacings := by
  intro direction
  cases direction <;> norm_num [spacings, CenteredSourceRegressions.spacings]

theorem manufactured_source_split :
    (FaceTable.model grid admitted spacings).divergence (lift grid (source grid)) = 0 ∧
    lift grid (candidate grid) = lift grid (source grid) - (FaceTable.model grid admitted spacings).gradient (pressureLift grid (pressure grid)) ∧
    (FaceTable.model grid admitted spacings).divergence (lift grid (candidate grid)) =
      (FaceTable.model grid admitted spacings).laplacian (pressureLift grid (pressure grid)) := by
  refine ⟨?_, ?_, ?_⟩
  · funext cell
    rw [divergence_cast _ _ _ _ coefficients_exact, source_rows]
    norm_num
  · funext face
    simp only [Pi.sub_apply, gradient_cast _ _ _ _ coefficients_exact, CenteredRegressionEvaluation.lift, candidate, Rat.cast_sub]
  · funext cell
    rw [divergence_cast _ _ _ _ coefficients_exact, laplacian_cast _ _ _ _ coefficients_exact, candidate_rows]

theorem manufactured_norms_and_orthogonality :
    squaredNorm grid (lift grid (candidate grid)) = 11628 ∧
    squaredNorm grid (lift grid (source grid)) = 3060 ∧
    squaredNorm grid (lift grid (qGradient grid coefficients (pressure grid))) = 8568 ∧
    pair grid (lift grid (source grid)) (lift grid (qGradient grid coefficients (pressure grid))) = 0 := by
  change (∑ face : Faces grid, lift grid (candidate grid) face ^ 2) = _ ∧
    (∑ face : Faces grid, lift grid (source grid) face ^ 2) = _ ∧
    (∑ face : Faces grid, lift grid (qGradient grid coefficients (pressure grid)) face ^ 2) = _ ∧
    (∑ face : Faces grid, lift grid (source grid) face * lift grid (qGradient grid coefficients (pressure grid)) face) = _
  rw [face_squared_cast, face_squared_cast, face_squared_cast, PressureEvaluation.pair_cast,
    gradient_numbers.2.2.1, gradient_numbers.2.1, gradient_numbers.1, gradient_numbers.2.2.2]
  norm_num

theorem raw_noncubic_axes_and_seams :
    (FaceTable.model noncubicLayout noncubic_layout_admitted spacings).gradient
        (pressureLift noncubicLayout (pressure noncubicLayout)) ⟨0, by decide⟩ = 2 ∧
    (FaceTable.model noncubicLayout noncubic_layout_admitted spacings).gradient
        (pressureLift noncubicLayout (pressure noncubicLayout)) ⟨2, by decide⟩ = -4 ∧
    (FaceTable.model noncubicLayout noncubic_layout_admitted spacings).gradient
        (pressureLift noncubicLayout (pressure noncubicLayout)) ⟨60, by decide⟩ = 6 ∧
    (FaceTable.model noncubicLayout noncubic_layout_admitted spacings).gradient
        (pressureLift noncubicLayout (pressure noncubicLayout)) ⟨105, by decide⟩ = 15 ∧
    (FaceTable.model noncubicLayout noncubic_layout_admitted spacings).gradient
        (pressureLift noncubicLayout (pressure noncubicLayout)) ⟨162, by decide⟩ = -60 ∧
    (FaceTable.model noncubicLayout noncubic_layout_admitted spacings).laplacian
        (pressureLift noncubicLayout (pressure noncubicLayout)) ⟨0, by decide⟩ = -405 := by
  simp only [gradient_cast _ _ _ _ coefficients_exact, laplacian_cast _ _ _ _ coefficients_exact,
    noncubic_samples.1, noncubic_samples.2.1, noncubic_samples.2.2.1,
    noncubic_samples.2.2.2.1, noncubic_samples.2.2.2.2.1, noncubic_samples.2.2.2.2.2.1]
  norm_num

theorem thin_normal_graph :
    (FaceTable.model thinOne thin_one_admitted spacings).gradient (pressureLift thinOne (rowPressure thinOne)) = 0 ∧
    (FaceTable.model thinTwo thin_two_admitted spacings).laplacian (pressureLift thinTwo (rowPressure thinTwo)) ⟨0, by decide⟩ = -9 ∧
    (FaceTable.model thinTwo thin_two_admitted spacings).laplacian (pressureLift thinTwo (rowPressure thinTwo)) ⟨3, by decide⟩ = 9 ∧
    (∑ face : Faces thinTwo, (FaceTable.model thinTwo thin_two_admitted spacings).gradient (pressureLift thinTwo (rowPressure thinTwo)) face ^ 2) = 135 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext face
    rw [gradient_cast _ _ _ _ coefficients_exact, thin_rows.1]
    norm_num
  · rw [laplacian_cast _ _ _ _ coefficients_exact, thin_rows.2.2.1]
    norm_num
  · rw [laplacian_cast _ _ _ _ coefficients_exact, thin_rows.2.2.2.1]
    norm_num
  · simp_rw [gradient_cast _ _ _ _ coefficients_exact]
    change (∑ face : Faces thinTwo, lift thinTwo (qGradient thinTwo coefficients (rowPressure thinTwo)) face ^ 2) = _
    rw [face_squared_cast, thin_rows.2.2.2.2]
    norm_num

theorem zero_X_null_mode :
    (FaceTable.model noncubicLayout noncubic_layout_admitted zeroX).gradient (pressureLift noncubicLayout (xPressure noncubicLayout)) = 0 ∧
    pressureLift noncubicLayout (xPressure noncubicLayout) ⟨0, by decide⟩ ≠ pressureLift noncubicLayout (xPressure noncubicLayout) ⟨1, by decide⟩ := by
  constructor
  · funext face
    rw [gradient_cast _ _ _ qZeroX (by intro direction; cases direction <;> norm_num [zeroX, qZeroX]), zero_coefficient_rows.1]
    norm_num
  · change (xPressure noncubicLayout 0 : ℝ) ≠ (xPressure noncubicLayout 1 : ℝ)
    rw [zero_coefficient_rows.2.1, zero_coefficient_rows.2.2.1]
    norm_num

theorem zero_Y_null_mode :
    (FaceTable.model thinTwo thin_two_admitted zeroY).gradient (pressureLift thinTwo (rowPressure thinTwo)) = 0 ∧
    pressureLift thinTwo (rowPressure thinTwo) ⟨0, by decide⟩ ≠ pressureLift thinTwo (rowPressure thinTwo) ⟨3, by decide⟩ := by
  constructor
  · funext face
    rw [gradient_cast _ _ _ qZeroY (by intro direction; cases direction <;> norm_num [zeroY, qZeroY]), zero_coefficient_rows.2.2.2.1]
    norm_num
  · change (rowPressure thinTwo 0 : ℝ) ≠ (rowPressure thinTwo 3 : ℝ)
    rw [zero_coefficient_rows.2.2.2.2.1, zero_coefficient_rows.2.2.2.2.2]
    norm_num

theorem gap_values :
    PressureGap.ell noncubicLayout spacings = 9 / 4 ∧ PressureGap.ell thinOne spacings = 64 / 9 ∧
    PressureGap.ell thinTwo spacings = 64 / 9 ∧ PressureGap.ell thinOne zeroY = 64 / 9 := by
  norm_num [PressureGap.ell, PressureGap.ellX, PressureGap.ellY, PressureGap.ellZ,
    noncubicLayout, thinOne, thinTwo, triple, spacings, CenteredSourceRegressions.spacings, zeroY,
    nx, ny, nz, component, Std.Array.make]

theorem centered_gradient :
    (FaceTable.model grid admitted spacings).gradient (pressureLift grid centeredPressure) =
      (FaceTable.model grid admitted spacings).gradient (pressureLift grid (pressure grid)) := by
  funext face
  rw [gradient_cast _ _ _ _ coefficients_exact, gradient_cast _ _ _ _ coefficients_exact, centered_numbers.1]

theorem centered_total : ∑ cell : Cells grid, pressureLift grid centeredPressure cell = 0 := by
  simp only [pressureLift]
  rw [← Rat.cast_sum, Fin.sum_univ_eq_sum_range, centered_numbers.2.1]
  norm_num

theorem inverse_manufactured :
    PressureGraph.Lplus grid admitted spacings spacings_positive
        (PressureGraph.divergenceMap grid admitted spacings (lift grid (candidate grid))) = pressureLift grid centeredPressure := by
  let rhs := PressureGraph.divergenceMap grid admitted spacings (lift grid (candidate grid))
  let psi := PressureGraph.Lplus grid admitted spacings spacings_positive rhs
  let first : PressureGraph.MeanZero grid := ⟨psi, PressureGraph.Lplus_meanZero grid admitted spacings spacings_positive rhs⟩
  let second : PressureGraph.MeanZero grid := ⟨pressureLift grid centeredPressure, centered_total⟩
  have same : PressureGraph.meanZeroL grid admitted spacings first = PressureGraph.meanZeroL grid admitted spacings second := by
    apply Subtype.ext
    change PressureGraph.laplacianMap grid admitted spacings psi =
      (FaceTable.model grid admitted spacings).laplacian (pressureLift grid centeredPressure)
    rw [PressureGraph.L_Lplus, PressureGraph.center_of_meanZero grid admitted ⟨rhs, Projection.divergence_meanZero grid admitted spacings _⟩]
    change (FaceTable.model grid admitted spacings).divergence (lift grid (candidate grid)) = _
    funext cell
    change (FaceTable.model grid admitted spacings).divergence (lift grid (candidate grid)) cell =
      -(FaceTable.model grid admitted spacings).divergence
        ((FaceTable.model grid admitted spacings).gradient (pressureLift grid centeredPressure)) cell
    rw [centered_gradient]
    exact congrFun manufactured_source_split.2.2 cell
  exact congrArg Subtype.val (PressureGraph.meanZeroL_injective grid admitted spacings spacings_positive same)

theorem projection_signs :
    Projection.Q grid admitted spacings spacings_positive (lift grid (candidate grid)) =
      -(FaceTable.model grid admitted spacings).gradient (pressureLift grid (pressure grid)) ∧
    Projection.P grid admitted spacings spacings_positive (lift grid (candidate grid)) = lift grid (source grid) := by
  have q : Projection.Q grid admitted spacings spacings_positive (lift grid (candidate grid)) =
      -(FaceTable.model grid admitted spacings).gradient (pressureLift grid (pressure grid)) := by
    rw [Projection.Q_apply, inverse_manufactured]
    change -(FaceTable.model grid admitted spacings).gradient (pressureLift grid centeredPressure) = _
    rw [centered_gradient]
  refine ⟨q, ?_⟩
  rw [Projection.P_apply, q, manufactured_source_split.2.1]
  abel

theorem lifting_energy_control :
    squaredNorm grid (Projection.Q grid admitted spacings spacings_positive (lift grid (candidate grid))) = 8568 ∧
    (∑ cell, PressureGraph.divergenceMap grid admitted spacings (lift grid (candidate grid)) cell *
      PressureGraph.Lplus grid admitted spacings spacings_positive
        (PressureGraph.divergenceMap grid admitted spacings (lift grid (candidate grid))) cell) = 8568 ∧
    Semantics.PressureBounds.squareSum (PressureGraph.divergenceMap grid admitted spacings (lift grid (candidate grid))) = 615060 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [projection_signs.1]
    simp only [squaredNorm, Pi.neg_apply, neg_sq]
    simp_rw [gradient_cast _ _ _ _ coefficients_exact]
    change (∑ face : Faces grid, lift grid (qGradient grid coefficients (pressure grid)) face ^ 2) = _
    rw [face_squared_cast, gradient_numbers.1]
    norm_num
  · rw [inverse_manufactured]
    change (∑ cell, (FaceTable.model grid admitted spacings).divergence (lift grid (candidate grid)) cell * pressureLift grid centeredPressure cell) = _
    rw [manufactured_source_split.2.2]
    simp_rw [laplacian_cast _ _ _ _ coefficients_exact]
    have value := cell_pair_cast grid centeredPressure (qLaplacian grid coefficients (pressure grid))
    rw [centered_numbers.2.2] at value
    simpa only [pressureLift, mul_comm, Rat.cast_ofNat] using value
  · change (∑ cell, (FaceTable.model grid admitted spacings).divergence (lift grid (candidate grid)) cell ^ 2) = _
    rw [manufactured_source_split.2.2]
    simp_rw [laplacian_cast _ _ _ _ coefficients_exact]
    change (∑ cell : Cells grid, pressureLift grid (qLaplacian grid coefficients (pressure grid)) cell ^ 2) = _
    rw [cell_squared_cast, energy_numbers.2.1]
    norm_num

theorem scalar_radius_checks :
    (615060 : ℝ) ≤ PressureGap.ell grid spacings * 300 ^ 2 ∧
    ¬(615060 : ℝ) ≤ PressureGap.ell grid spacings * 0 ^ 2 ∧ (8568 : ℝ) ≤ 300 ^ 2 := by
  norm_num [PressureGap.ell, PressureGap.ellX, PressureGap.ellY, PressureGap.ellZ,
    grid, triple, spacings, CenteredSourceRegressions.spacings, nx, ny, nz, component, Std.Array.make]

end
end Navier.Channel3.Certificate.PressureRegressions
