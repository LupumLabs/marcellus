import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Semantics
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.Evaluation

/-! The physical units of the returned signed register and common binary exponent. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Source.SharedArithmetic (intDenote natDenote)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def signedRatioValue (numerator : Source.PhaseForm) (power : I32) : ℝ :=
  (intDenote numerator : ℝ) * (2 : ℝ) ^ power.val / 8442559125

def catalogueWaveSquare (mode : Fin 3) : ℤ :=
  (responseBand.frequency mode).wavevector 0 ^ 2 + (responseBand.frequency mode).wavevector 1 ^ 2

def modalGram (words : EndpointWords) (order : Usize) (mode : Fin 3) : ℝ :=
  ∑ phase : Fin 2, endpointGram (entry (entry words mode) phase) order

def originalWordDifference (parameters : Array U64 6#usize)
    (source target : EndpointWords) (sourceOrder targetOrder : Usize) (mode : Fin 3) : ℝ :=
  wordValue (entry parameters (0 : Fin 6)).val *
    wordValue (entry parameters (5 : Fin 6)).val ^ 4 * (catalogueWaveSquare mode : ℝ) ^ 2 *
    (modalGram target targetOrder mode - modalGram source sourceOrder mode) / (2 * 840 ^ 2 * 12252240)

theorem original_word_difference (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (source target : EndpointWords) (sourceOrder targetOrder : Usize) (mode : Fin 3) :
    originalWordDifference receipt.operator.«parameters».bits source target sourceOrder targetOrder mode =
      modeVerticalEnstrophy (originalParameters receipt admitted) mode (endpointSlope target targetOrder mode) -
      modeVerticalEnstrophy (originalParameters receipt admitted) mode (endpointSlope source sourceOrder mode) := by
  have wave : integerWaveSquare (capturedRows receipt mode 0) = catalogueWaveSquare mode := by
    unfold integerWaveSquare catalogueWaveSquare
    rw [captured_frequency, captured_frequency]
  unfold modeVerticalEnstrophy
  rw [endpoint_mode_integral, endpoint_mode_integral, captured_waveSquare receipt admitted mode 0,
    captured_depth receipt admitted mode 0, wave]
  simp only [originalWordDifference, captured_parameters, modalGram]
  ring

theorem signed_ratio_difference (parameters : Array U64 6#usize)
    (source target : EndpointWords) (sourceOrder targetOrder : Usize) (mode : Fin 3)
    (output : Source.PhaseForm) (power exponent : I32)
    (physical : NavierVerticalEnstrophySource.free_surface.response.vertical_enstrophy.kernel.PhysicalScale)
    (difference : ℤ)
    (powerValue : power.val = 2 * exponent.val + physical.exponent.val - 10 - 1)
    (numeratorValue : intDenote output =
      difference * (catalogueWaveSquare mode)^2 * (natDenote physical.mantissa : ℤ))
    (physicalValue : (natDenote physical.mantissa : ℝ) * (2 : ℝ) ^ physical.exponent.val =
      wordValue (entry parameters (0 : Fin 6)).val * wordValue (entry parameters (5 : Fin 6)).val ^ 4)
    (differenceValue : (difference : ℝ) * (2 : ℝ) ^ (2 * exponent.val) =
      modalGram target targetOrder mode - modalGram source sourceOrder mode) :
    signedRatioValue output power = originalWordDifference parameters source target sourceOrder targetOrder mode := by
  have powerFactor : (2 : ℝ) ^ power.val =
      (2 : ℝ) ^ (2 * exponent.val) * (2 : ℝ) ^ physical.exponent.val / 2048 := by
    have nz : (2 : ℝ) ≠ 0 := by norm_num
    rw [powerValue, zpow_sub₀ nz, zpow_sub₀ nz, zpow_add₀ nz]
    norm_num
    ring
  have casted : (intDenote output : ℝ) =
      (difference : ℝ) * (catalogueWaveSquare mode : ℝ)^2 * (natDenote physical.mantissa : ℝ) := by
    exact_mod_cast numeratorValue
  rw [signedRatioValue, casted, powerFactor, originalWordDifference, ← physicalValue, ← differenceValue]
  ring

end
end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
