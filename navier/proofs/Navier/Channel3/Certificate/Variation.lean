import Navier.Channel3.Certificate.BilinearBounds

/-! Counted bilinear and symmetric-form variation bounds. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate

open FaceTable CenteredTransport
noncomputable section

theorem linear_part_variation (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v z e : Faces grid → ℝ) :
    linearPart grid admitted c (v + z) e - linearPart grid admitted c v e = linearPart grid admitted c z e := by
  simp only [linearPart, add_left, add_right]
  abel

theorem linear_part_norm (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (z e : Faces grid → ℝ) :
    countedNorm grid (linearPart grid admitted c z e) ≤
      2 * kappa grid c * countedNorm grid z * countedNorm grid e := by
  calc
    countedNorm grid (linearPart grid admitted c z e) ≤
        countedNorm grid (B grid admitted c z e) + countedNorm grid (B grid admitted c e z) := counted_add grid _ _
    _ ≤ kappa grid c * countedNorm grid z * countedNorm grid e +
        kappa grid c * countedNorm grid e * countedNorm grid z :=
      add_le_add (bilinear_norm grid admitted c z e) (bilinear_norm grid admitted c e z)
    _ = _ := by ring

theorem linear_variation_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v z e : Faces grid → ℝ) :
    countedNorm grid (linearPart grid admitted c (v + z) e - linearPart grid admitted c v e) ≤
      2 * kappa grid c * countedNorm grid z * countedNorm grid e := by
  rw [linear_part_variation]
  exact linear_part_norm grid admitted c z e

theorem strain_absolute_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (z e : Faces grid → ℝ) :
    |H grid admitted c z e| ≤ kappa grid c * countedNorm grid z * countedNorm grid e ^ 2 := by
  rw [H, abs_neg]
  calc
    |pair grid z (convection grid admitted c e)| ≤
        countedNorm grid z * countedNorm grid (convection grid admitted c e) := pair_cauchy grid _ _
    _ ≤ countedNorm grid z * (kappa grid c * countedNorm grid e ^ 2) :=
      mul_le_mul_of_nonneg_left (convection_norm grid admitted c e) (counted_nonnegative grid z)
    _ = _ := by ring

theorem strain_variation_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v z e : Faces grid → ℝ) :
    |H grid admitted c (v + z) e - H grid admitted c v e| ≤
      kappa grid c * countedNorm grid z * countedNorm grid e ^ 2 := by
  rw [H_add_candidate, add_sub_cancel_left]
  exact strain_absolute_bound grid admitted c z e

/-- The change and direction are source-solenoidal; the base candidate cancels. -/
theorem symmetric_variation_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v z e : Faces grid → ℝ)
    (change_closed : ∀ cell, (FaceTable.model grid admitted c).divergence z cell = 0)
    (direction_closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0) :
    |pair grid e (linearPart grid admitted c (v + z) e - linearPart grid admitted c v e)| ≤
      kappa grid c * countedNorm grid z * countedNorm grid e ^ 2 := by
  rw [linear_part_variation, strain_solenoidal grid admitted c z e direction_closed change_closed]
  exact strain_absolute_bound grid admitted c z e

theorem weighted_strain_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (nonnegative : 0 ≤ volume) (z e : Faces grid → ℝ) :
    |volume * H grid admitted c z e| ≤ volume * kappa grid c * countedNorm grid z * countedNorm grid e ^ 2 := by
  rw [abs_mul, abs_of_nonneg nonnegative]
  have scaled := mul_le_mul_of_nonneg_left (strain_absolute_bound grid admitted c z e) nonnegative
  nlinarith

def volumeNorm (grid : ChannelLayout3) (volume : ℝ) (u : Faces grid → ℝ) : ℝ :=
  Real.sqrt volume * countedNorm grid u

theorem volume_bilinear_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (positive : 0 < volume) (v w : Faces grid → ℝ) :
    volumeNorm grid volume (B grid admitted c v w) ≤
      (kappa grid c / Real.sqrt volume) * volumeNorm grid volume v * volumeNorm grid volume w := by
  have root_positive : 0 < Real.sqrt volume := Real.sqrt_pos.mpr positive
  unfold volumeNorm
  calc
    Real.sqrt volume * countedNorm grid (B grid admitted c v w) ≤
        Real.sqrt volume * (kappa grid c * countedNorm grid v * countedNorm grid w) :=
      mul_le_mul_of_nonneg_left (bilinear_norm grid admitted c v w) root_positive.le
    _ = _ := by field_simp

end
end Navier.Channel3.Certificate
