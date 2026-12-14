import Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord
import Navier.FreeSurfaceResponseResidualSource.WordAdmission

/-! A decoded original unit-time word has a separate exact dyadic chart.
Its denominator can require 1075 bits without consuming coefficient capacity.
The emitted time-chart proof below the producer supplies the actual decoder
call and register construction that instantiate these value identities. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseResidualSource
open free_surface.response.residual

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem real_parts (word : U64) (part : Parts) (decoded : WordAdmission.Decoded word part) :
    (if part.negative then -(part.mantissa.val : ℝ) else (part.mantissa.val : ℝ)) *
      (2 : ℝ) ^ part.exponent.val = wordValue word.val := by
  have exact : (WordAdmission.partsValue part : ℝ) = wordValue word.val := by
    rw [decoded.exact, ResidualWords.rationalWord_cast]
  unfold WordAdmission.partsValue at exact
  push_cast at exact
  cases sign : part.negative <;> simpa [sign] using exact

theorem nonzero_sign (word : U64) (part : Parts) (decoded : WordAdmission.Decoded word part)
    (admitted : CatalogueObservation.TimeWord.Admitted word.val) (nonzero : part.mantissa.val ≠ 0) :
    part.negative = false := by
  have nonnegative := (CatalogueObservation.TimeWord.range word.val admitted).1
  have original := real_parts word part decoded
  have mantissaPositive : 0 < (part.mantissa.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero nonzero
  have powerPositive : 0 < (2 : ℝ) ^ part.exponent.val := zpow_pos (by norm_num) _
  cases sign : part.negative with
  | false => rfl
  | true =>
    rw [sign, if_pos rfl] at original
    have negative := mul_neg_of_neg_of_pos (neg_neg_of_pos mantissaPositive) powerPositive
    linarith

theorem nonpositive_exponent (word : U64) (part : Parts) (decoded : WordAdmission.Decoded word part)
    (admitted : CatalogueObservation.TimeWord.Admitted word.val) (nonzero : part.mantissa.val ≠ 0) :
    part.exponent.val ≤ 0 := by
  have original := real_parts word part decoded
  rw [nonzero_sign word part decoded admitted nonzero] at original
  simp only [Bool.false_eq_true, ↓reduceIte] at original
  have upper := (CatalogueObservation.TimeWord.range word.val admitted).2
  have mantissaLower : 1 ≤ (part.mantissa.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nonzero
  by_contra positive
  have powerLower : 2 ≤ (2 : ℝ) ^ part.exponent.val := by
    simpa only [zpow_one] using
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (1 : ℤ) ≤ part.exponent.val))
  nlinarith

def fractional (part : Parts) : ℕ :=
  if part.mantissa.val = 0 then 0 else (-part.exponent.val).toNat

theorem fractional_bound (word : U64) (part : Parts) (decoded : WordAdmission.Decoded word part)
    (admitted : CatalogueObservation.TimeWord.Admitted word.val) : fractional part ≤ 1074 := by
  unfold fractional
  split_ifs with zero
  · omega
  · have ceiling := nonpositive_exponent word part decoded admitted zero
    have floor := decoded.lower
    omega

theorem chart_exact (word : U64) (part : Parts) (decoded : WordAdmission.Decoded word part)
    (admitted : CatalogueObservation.TimeWord.Admitted word.val) :
    (part.mantissa.val : ℝ) / (2 : ℝ) ^ fractional part = wordValue word.val := by
  have original := real_parts word part decoded
  by_cases zero : part.mantissa.val = 0
  · have valueZero : wordValue word.val = 0 := by simpa [zero] using original.symm
    simp [zero, valueZero]
  · rw [nonzero_sign word part decoded admitted zero] at original
    simp only [Bool.false_eq_true, ↓reduceIte] at original
    have ceiling := nonpositive_exponent word part decoded admitted zero
    have exponent : part.exponent.val = -((fractional part : ℕ) : ℤ) := by
      simp only [fractional, if_neg zero]
      omega
    rw [exponent, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at original
    exact original

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues
