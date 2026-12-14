import Navier.FreeSurface.ResidualKinematic
import Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime

/-! Exact rational quadratic and physical affine-time square integral. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualKinematic

namespace Navier.FreeSurface.ResidualKinematicIntegral

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def firstCoefficient (context : free_surface.residual.Context) (native0 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Nat) (phase : Fin 2) : Int :=
  (wordValue (arrayEntry eta1 phase) - wordValue (arrayEntry eta0 phase)) * 32 * (rate : Int) -
    signedValue context.beta * signedValue (arrayEntry native0 phase)

def slopeCoefficient (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (phase : Fin 2) : Int := z1 context.beta (arrayEntry native0 phase) (arrayEntry native1 phase)

def normalizedSquare (first second : Fin 2 → ℚ) : ℚ :=
  ∑ phase, (first phase ^ 2 + first phase * second phase + second phase ^ 2 / 3)

def coefficientVector (coefficient : Fin 2 → ℚ) : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  WithLp.toLp 2 (fun phase => (coefficient phase : ℝ))

theorem raw_numerator_coefficients (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Nat) :
    rawNumerator context native0 native1 eta0 eta1 rate =
      ∑ phase : Fin 2, quadratic (firstCoefficient context native0 eta0 eta1 rate phase)
        (slopeCoefficient context native0 native1 phase) := by
  rw [rawNumerator, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro phase _
  simp only [dif_pos phase.isLt, firstCoefficient, slopeCoefficient]
  rfl

theorem quadratic_ratio (first second : Int) (d : Nat) (positive : 0 < d) :
    (quadratic first second : ℚ) / (d ^ 2 * 192 : Nat) =
      (1 / 32 : ℚ) * (((first : ℚ) / d) ^ 2 + ((first : ℚ) / d) * ((second : ℚ) / d) +
        ((second : ℚ) / d) ^ 2 / 3) := by
  have nonzero : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  simp only [quadratic, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

theorem numerator_rational (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate d : Nat) (positive : 0 < d) :
    (rawNumerator context native0 native1 eta0 eta1 rate : ℚ) / (d ^ 2 * 192 : Nat) =
      (1 / 32 : ℚ) * normalizedSquare
        (fun phase => (firstCoefficient context native0 eta0 eta1 rate phase : ℚ) / d)
        (fun phase => (slopeCoefficient context native0 native1 phase : ℚ) / d) := by
  rw [raw_numerator_coefficients]
  simp only [Int.cast_sum, Finset.sum_div, normalizedSquare, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro phase _
  exact quadratic_ratio _ _ d positive

theorem normalized_square_integral (first second : Fin 2 → ℚ) :
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.squareIntegral
      (coefficientVector first) (coefficientVector second) =
      ((1 / 32 * normalizedSquare first second : ℚ) : ℝ) := by
  simp only [Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.squareIntegral,
    Navier.Semantics.FreeSurfaceCellCertificate.step, coefficientVector, PiLp.norm_sq_eq_of_L2,
    PiLp.inner_apply, normalizedSquare, Finset.sum_add_distrib,
    Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat,
    one_div, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, RCLike.conj_to_real]
  simp only [mul_comm, ← Finset.sum_div]
  ring

def commonDenominator (context : free_surface.residual.Context) : Nat :=
  natValue context.native_denominator * scale

def firstVector (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 : SignedArray) : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  coefficientVector (fun phase => (firstCoefficient context native0 (etaStart receipt) (etaEnd receipt)
    (natValue context.kappa_denominator * scale) phase : ℚ) / commonDenominator context)

def slopeVector (context : free_surface.residual.Context) (native0 native1 : SignedArray) :
    Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector :=
  coefficientVector (fun phase => (slopeCoefficient context native0 native1 phase : ℚ) / commonDenominator context)

theorem kinematic_square_success (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (out : ResidualRational.Stored)
    (actual : free_surface.residual.kinematic context receipt native0 native1 = ok (.Ok out)) :
    (ResidualRational.value out : ℝ) =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.squareIntegral
        (firstVector context receipt native0) (slopeVector context native0 native1) := by
  have correct := kinematic_success context receipt native0 native1 out actual
  have positive : 0 < commonDenominator context :=
    Nat.mul_pos correct.2.1 (by unfold scale; positivity)
  rw [correct.2.2.1, firstVector, slopeVector, normalized_square_integral]
  congr 1
  exact numerator_rational context native0 native1 (etaStart receipt) (etaEnd receipt)
    (natValue context.kappa_denominator * scale) (commonDenominator context) positive

theorem kinematic_affine_integral_success (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (out : ResidualRational.Stored) (start : ℝ)
    (actual : free_surface.residual.kinematic context receipt native0 native1 = ok (.Ok out)) :
    (∫ t in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
      ‖firstVector context receipt native0 +
        ((t - start) / Navier.Semantics.FreeSurfaceCellCertificate.step) •
          slopeVector context native0 native1‖ ^ 2) = (ResidualRational.value out : ℝ) := by
  rw [Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.square_integral,
    ← kinematic_square_success context receipt native0 native1 out actual]

private theorem first_fraction (height0 height1 beta native0 dk da s h : ℚ)
    (dk_ne : dk ≠ 0) (s_ne : s ≠ 0) (h_ne : h ≠ 0) (related : da = h * dk) :
    ((height1 - height0) * 32 * (dk * s) - beta * native0) / (da * s) =
      32 * (height1 / h - height0 / h) - (beta / s) * (native0 / da) := by
  rw [related]
  field_simp

private theorem slope_fraction (beta native0 native1 da s : ℚ) :
    (beta * native0 - beta * native1) / (da * s) =
      (beta / s) * (native0 / da - native1 / da) := by
  ring

theorem first_coefficient_ratio (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 : SignedArray) (phase : Fin 2) (positive : 0 < natValue context.kappa_denominator)
    (related : natValue context.native_denominator = 2 ^ 44 * natValue context.kappa_denominator) :
    (firstCoefficient context native0 (etaStart receipt) (etaEnd receipt)
      (natValue context.kappa_denominator * scale) phase : ℚ) / commonDenominator context =
      32 * ((wordValue (arrayEntry (etaEnd receipt) phase) : ℚ) / 2 ^ 44 -
        (wordValue (arrayEntry (etaStart receipt) phase) : ℚ) / 2 ^ 44) -
      ((signedValue context.beta : ℚ) / scale) *
        ((signedValue (arrayEntry native0 phase) : ℚ) / natValue context.native_denominator) := by
  have dk_ne : (natValue context.kappa_denominator : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  have s_ne : (scale : ℚ) ≠ 0 := by norm_num [scale]
  have related_rat : (natValue context.native_denominator : ℚ) =
      (2 : ℚ) ^ 44 * (natValue context.kappa_denominator : ℚ) := by exact_mod_cast related
  simp only [firstCoefficient, commonDenominator, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul]
  exact first_fraction _ _ _ _ _ _ _ _ dk_ne s_ne (by norm_num) related_rat

theorem slope_coefficient_ratio (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (phase : Fin 2) :
    (slopeCoefficient context native0 native1 phase : ℚ) / commonDenominator context =
      ((signedValue context.beta : ℚ) / scale) *
        (((signedValue (arrayEntry native0 phase) : ℚ) / natValue context.native_denominator) -
          ((signedValue (arrayEntry native1 phase) : ℚ) / natValue context.native_denominator)) := by
  simp only [slopeCoefficient, z1, commonDenominator, Int.cast_sub, Int.cast_mul, Nat.cast_mul]
  exact slope_fraction _ _ _ _ _

theorem decoded_eta_word (phase : free_surface.Q44Phase) (i : Fin 2) :
    wordValue (arrayEntry phase.words i) = Navier.FreeSurface.Word.wordValue (Navier.FreeSurface.Evolution.phaseWord phase i) := rfl

/-- Algebra on constructor-derived scalar and endpoint facts. -/
theorem vectors_of_endpoint_facts (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (start : ℝ)
    (positive : 0 < natValue context.kappa_denominator)
    (related : natValue context.native_denominator = 2 ^ 44 * natValue context.kappa_denominator)
    (beta : (signedValue context.beta : ℚ) / scale =
      Navier.Semantics.FreeSurfacePolynomial.beta (Navier.FreeSurface.Meaning.semanticWords receipt.reconstruction.chart))
    (endpoint0 : ∀ phase : Fin 2, (signedValue (arrayEntry native0 phase) : ℚ) / natValue context.native_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint receipt.reconstruction false phase)
    (endpoint1 : ∀ phase : Fin 2, (signedValue (arrayEntry native1 phase) : ℚ) / natValue context.native_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint receipt.reconstruction true phase) :
    firstVector context receipt native0 =
        Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start ∧
      slopeVector context native0 native1 =
        Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start
            (start + Navier.Semantics.FreeSurfaceCellCertificate.step) -
          Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start := by
  constructor
  · apply PiLp.ext
    intro phase
    change (((firstCoefficient context native0 (etaStart receipt) (etaEnd receipt)
      (natValue context.kappa_denominator * scale) phase : ℚ) / commonDenominator context : ℚ) : ℝ) = _
    rw [first_coefficient_ratio context receipt native0 phase positive related, beta, endpoint0 phase]
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow,
      etaStart, etaEnd, decoded_eta_word,
      Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy,
      Navier.Semantics.FreeSurfaceSourceCharges.heightRate, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Navier.Semantics.FreeSurfaceSourceCell.decode_apply]
    rw [Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint_cast _ false start phase]
    norm_num [Navier.Semantics.FreeSurfaceCellCertificate.step]
  · apply PiLp.ext
    intro phase
    change (((slopeCoefficient context native0 native1 phase : ℚ) / commonDenominator context : ℚ) : ℝ) = _
    rw [slope_coefficient_ratio, beta, endpoint0 phase, endpoint1 phase]
    simp only [Rat.cast_sub, Rat.cast_mul,
      Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint_cast _ false start phase,
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint_cast _ true start phase]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

/-- The constructor and endpoint layer discharges these coordinate equalities. -/
private theorem source_integral_of_coefficients (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (out : ResidualRational.Stored) (start : ℝ)
    (actual : free_surface.residual.kinematic context receipt native0 native1 = ok (.Ok out))
    (first : firstVector context receipt native0 =
      Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start)
    (slope : slopeVector context native0 native1 =
      Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start
          (start + Navier.Semantics.FreeSurfaceCellCertificate.step) -
        Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start) :
    (∫ t in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
      ‖Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start t‖ ^ 2) =
        (ResidualRational.value out : ℝ) := by
  rw [Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.source_kinematic_square_integral,
    ← slope, ← first, ← kinematic_square_success context receipt native0 native1 out actual]

/-- The Context layer supplies these facts from actual constructor and endpoint calls. -/
theorem source_integral_of_endpoint_facts (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (out : ResidualRational.Stored) (start : ℝ)
    (actual : free_surface.residual.kinematic context receipt native0 native1 = ok (.Ok out))
    (positive : 0 < natValue context.kappa_denominator)
    (related : natValue context.native_denominator = 2 ^ 44 * natValue context.kappa_denominator)
    (beta : (signedValue context.beta : ℚ) / scale =
      Navier.Semantics.FreeSurfacePolynomial.beta (Navier.FreeSurface.Meaning.semanticWords receipt.reconstruction.chart))
    (endpoint0 : ∀ phase : Fin 2, (signedValue (arrayEntry native0 phase) : ℚ) / natValue context.native_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint receipt.reconstruction false phase)
    (endpoint1 : ∀ phase : Fin 2, (signedValue (arrayEntry native1 phase) : ℚ) / natValue context.native_denominator =
      Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint receipt.reconstruction true phase) :
    (∫ t in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
      ‖Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start t‖ ^ 2) =
        (ResidualRational.value out : ℝ) := by
  have vectors := vectors_of_endpoint_facts context receipt native0 native1 start positive related beta endpoint0 endpoint1
  exact source_integral_of_coefficients context receipt native0 native1 out start actual vectors.1 vectors.2

/-- Actual constructor and native endpoint calls connect the stored square to the receipt. -/
theorem source_kinematic_integral_success (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (out : ResidualRational.Stored) (start : ℝ)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (endpoint0 : ∀ phase : Fin 2, free_surface.residual.Context.endpoint context
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.force_start phase)
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.eta_start phase)
      false = ok (.Ok (arrayEntry native0 phase)))
    (endpoint1 : ∀ phase : Fin 2, free_surface.residual.Context.endpoint context
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.force_end phase)
      (Navier.FreeSurface.Evolution.phaseWord receipt.reconstruction.eta_end phase)
      false = ok (.Ok (arrayEntry native1 phase)))
    (actual : free_surface.residual.kinematic context receipt native0 native1 = ok (.Ok out)) :
    (∫ t in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
      ‖Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start t‖ ^ 2) =
        (ResidualRational.value out : ℝ) := by
  have facts := ResidualContext.context_new_kinematic_facts receipt m context constructed
  apply source_integral_of_endpoint_facts context receipt native0 native1 out start actual
    facts.1 facts.2.1
  · simpa only [scale, Nat.cast_pow, Nat.cast_ofNat] using facts.2.2
  · intro phase
    exact ResidualContext.endpoint_source_success receipt m context false phase
      (arrayEntry native0 phase) constructed (endpoint0 phase)
  · intro phase
    exact ResidualContext.endpoint_source_success receipt m context true phase
      (arrayEntry native1 phase) constructed (endpoint1 phase)

end
end Navier.FreeSurface.ResidualKinematicIntegral
