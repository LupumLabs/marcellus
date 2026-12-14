import Navier.HangingFaceFluxSource.RT0Episode.Generated

/-! Exact arithmetic for a rational threshold expressed in amount words. -/

open Aeneas Aeneas.Std Result WP
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

set_option autoImplicit false

/-- The two inclusive endpoint tests, before checking the denominator. -/
def ThresholdBounds (threshold : episode.Rt0Threshold) (guard : episode.Rt0Guard) : Prop :=
  guard.lower.val * threshold.denominator.val ≤ threshold.numerator.val ∧
    threshold.numerator.val ≤ guard.upper.val * threshold.denominator.val

/-- A valid threshold lies in the closed guard band. -/
def ThresholdInBand (threshold : episode.Rt0Threshold) (guard : episode.Rt0Guard) : Prop :=
  0 < threshold.denominator.val ∧ ThresholdBounds threshold guard

/-- Every pair of input words multiplies exactly, including two maximal words. -/
theorem threshold_product_spec (value factor : U32) :
    episode.threshold_product value factor ⦃ product => product.val = value.val * factor.val ⦄ := by
  have bound : value.val * factor.val ≤ U64.max :=
    (Nat.mul_le_mul value.le_max factor.le_max).trans (by rw [U64.max_eq]; decide)
  unfold episode.threshold_product
  simp only [lift, bind_tc_ok]
  simpa only [U32.cast_U64_val_eq] using (U64.mul_spec (x := UScalar.cast .U64 value)
    (y := UScalar.cast .U64 factor) (by simpa only [U32.cast_U64_val_eq] using bound))

/-- The captured guard test checks exactly the two closed-band inequalities.
Admission checks denominator validity separately. -/
theorem threshold_fits_spec (threshold : episode.Rt0Threshold) (guard : episode.Rt0Guard) :
    episode.threshold_fits threshold guard ⦃ b => b = true ↔ ThresholdBounds threshold guard ⦄ := by
  unfold episode.threshold_fits ThresholdBounds
  simp only [lift, bind_tc_ok]
  step with threshold_product_spec as ⟨lower, lowerValue⟩
  split <;> rename_i lowerTest
  · step with threshold_product_spec as ⟨upper, upperValue⟩
    simp only [UScalar.le_equiv, U32.cast_U64_val_eq, lowerValue] at lowerTest
    simp only [decide_eq_true_eq, UScalar.le_equiv, U32.cast_U64_val_eq,
      upperValue, lowerTest, true_and]
  · simp only [UScalar.le_equiv, U32.cast_U64_val_eq, lowerValue] at lowerTest
    simp [lowerTest]

end Navier.HangingFaceFluxSource.RT0Episode
