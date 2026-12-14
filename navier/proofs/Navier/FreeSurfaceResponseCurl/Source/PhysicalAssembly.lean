import Navier.FreeSurfaceResponseCurl.Source.Assembly

/-! Interpretation of the Cartesian integers in the physical depth and wave chart. -/

open Aeneas Aeneas.Std NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeTraction
open free_surface.response.vorticity
open SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section

def waveWords (wave : Array I32 2#usize) : Fin 2 → ℤ :=
  fun j => (entry wave j).val

def phaseCoefficient (h k₀ : ℝ) (n : Fin 2 → ℤ) (same other : kernel.Jets)
    (phase : Usize) (exponent : ℤ) : Fin 3 → ℝ :=
  let s := integerWaveNorm n
  let poloidal := (phaseSign phase : ℝ) * (jetValue other .poloidalCurvature exponent -
    s * k₀ ^ 2 * h ^ 2 * jetValue other .poloidalValue exponent)
  let gradient := s * k₀ ^ 2 * h * jetValue same .transverseGradient exponent
  let divisor := s * k₀ * h ^ 2
  ![((-(n 1 : ℝ)) * poloidal - (n 0 : ℝ) * gradient) / divisor,
    ((n 0 : ℝ) * poloidal - (n 1 : ℝ) * gradient) / divisor,
    (phaseSign phase : ℝ) * s * k₀ ^ 2 * jetValue other .transverseValue exponent]

private theorem chart_align (field base target : ℤ) (shift : ℕ)
    (alignment : (shift : ℤ) = target - base) :
    (2 : ℝ) ^ shift * (2 : ℝ) ^ (field + base) = (2 : ℝ) ^ (field + target) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), alignment]
  congr 1
  ring

private theorem chart_square (exponent : ℤ) :
    (2 : ℝ) ^ (2 * exponent) = ((2 : ℝ) ^ exponent) ^ 2 := by
  rw [two_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), pow_two]

theorem phase_assembly_value
    (same other : kernel.Jets) (phase : Usize) (wave : Array I32 2#usize)
    (scale : kernel.PhysicalScale) (norm : U64) (output : Array VorticityCoefficient 3#usize)
    (exponent eh ek base : ℤ) (h k₀ : ℝ)
    (physical : PhysicalMeaning scale exponent h k₀ eh ek base)
    (assembled : AssembledPhase same other phase wave scale norm output)
    (axis : Fin 3) :
    coefficientValue (entry output axis) = phaseCoefficient h k₀ (waveWords wave) same other phase exponent axis := by
  have normValue : (norm.val : ℝ) = integerWaveNorm (waveWords wave) := by
    unfold integerWaveNorm waveWords
    exact_mod_cast assembled.norm_eq
  have hPos : (0 : ℝ) < scale.h.val := by exact_mod_cast physical.depth_mantissa_pos
  have kPos : (0 : ℝ) < scale.k0.val := by exact_mod_cast physical.wave_mantissa_pos
  have sPos : (0 : ℝ) < norm.val := by exact_mod_cast assembled.norm_pos
  have baseTwo : (2 : ℝ) ≠ 0 := by norm_num
  have wrrAlign :
      (2 : ℝ) ^ scale.w_rr_shift.val * (2 : ℝ) ^ (exponent + base) = 2 ^ exponent := by
    simpa only [add_zero] using chart_align exponent base 0 _ (by simpa only [zero_sub] using physical.wrr_shift)
  have wAlign : (2 : ℝ) ^ scale.w_shift.val * (2 : ℝ) ^ (exponent + base) =
      (2 : ℝ) ^ exponent * ((2 : ℝ) ^ ek) ^ 2 * ((2 : ℝ) ^ eh) ^ 2 := by
    rw [chart_align exponent base _ _ physical.w_shift, zpow_add₀ baseTwo, mul_add,
      zpow_add₀ baseTwo, chart_square, chart_square]
    ring
  have brAlign : (2 : ℝ) ^ scale.b_r_shift.val * (2 : ℝ) ^ (exponent + base) =
      (2 : ℝ) ^ exponent * ((2 : ℝ) ^ ek) ^ 2 * (2 : ℝ) ^ eh := by
    rw [chart_align exponent base _ _ physical.br_shift, zpow_add₀ baseTwo, zpow_add₀ baseTwo, chart_square]
    ring
  have pValue : (rawPoloidal scale norm other phase : ℝ) * (2 : ℝ) ^ (exponent + base) / 2520 =
      (phaseSign phase : ℝ) * (jetValue other .poloidalCurvature exponent -
        integerWaveNorm (waveWords wave) * k₀ ^ 2 * h ^ 2 * jetValue other .poloidalValue exponent) := by
    simp only [rawPoloidal, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
      jetValue, jetInteger, ← physical.wave_value, ← physical.depth_value, ← normValue]
    rw [mul_assoc, sub_mul, mul_assoc (intDenote other.w_rr : ℝ), wrrAlign,
      mul_assoc _ ((2 : ℝ) ^ scale.w_shift.val), wAlign]
    ring
  have brValue :
      (rawTransverseGradient scale norm same : ℝ) * (2 : ℝ) ^ (exponent + base) / 2520 =
        integerWaveNorm (waveWords wave) * k₀ ^ 2 * h * jetValue same .transverseGradient exponent := by
    simp only [rawTransverseGradient, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
      jetValue, jetInteger, ← physical.wave_value, ← physical.depth_value, ← normValue]
    rw [mul_assoc _ ((2 : ℝ) ^ scale.b_r_shift.val), brAlign]
    ring
  have exponentScale : (2 : ℝ) ^ (exponent + base) =
      (2 : ℝ) ^ scale.horizontal_exponent.val * (2 : ℝ) ^ ek * ((2 : ℝ) ^ eh) ^ 2 := by
    rw [physical.horizontal_exp, ← chart_square, ← zpow_add₀ baseTwo, ← zpow_add₀ baseTwo]
    congr 1
    ring
  have horizontalValue (numerator : ℤ) :
      (numerator : ℝ) * (2 : ℝ) ^ scale.horizontal_exponent.val /
        ((horizontalDenominatorUnit scale * norm.val : ℕ) : ℝ) =
      ((numerator : ℝ) * (2 : ℝ) ^ (exponent + base) / 2520) /
        (integerWaveNorm (waveWords wave) * k₀ * h ^ 2) := by
    rw [exponentScale, ← physical.wave_value, ← physical.depth_value, ← normValue]
    unfold horizontalDenominatorUnit
    push_cast
    field_simp [hPos.ne', kPos.ne', sPos.ne', zpow_ne_zero _ baseTwo]
  have alignCombination (a b : ℤ) :
      ((a * rawPoloidal scale norm other phase - b * rawTransverseGradient scale norm same : ℤ) : ℝ) *
        (2 : ℝ) ^ (exponent + base) / 2520 =
      (a : ℝ) * ((rawPoloidal scale norm other phase : ℝ) * (2 : ℝ) ^ (exponent + base) / 2520) -
      (b : ℝ) * ((rawTransverseGradient scale norm same : ℝ) * (2 : ℝ) ^ (exponent + base) / 2520) := by
    push_cast
    ring
  unfold coefficientValue
  change (intDenote (entry output axis).signed_numerator : ℝ) * _ / _ = _
  rw [assembled.numerator_eq axis, assembled.denominator_eq axis, assembled.exponent_eq axis]
  fin_cases axis
  · change (↑(rawNumerator same other phase wave scale norm 0) : ℝ) * (2 : ℝ) ^
        scale.horizontal_exponent.val / ((horizontalDenominatorUnit scale * norm.val : ℕ) : ℝ) =
      phaseCoefficient h k₀ (waveWords wave) same other phase exponent 0
    rw [horizontalValue]
    simp only [rawNumerator, Matrix.cons_val_zero]
    rw [alignCombination, pValue, brValue]
    simp [phaseCoefficient, waveWords]
  · change (↑(rawNumerator same other phase wave scale norm 1) : ℝ) * (2 : ℝ) ^
        scale.horizontal_exponent.val / ((horizontalDenominatorUnit scale * norm.val : ℕ) : ℝ) =
      phaseCoefficient h k₀ (waveWords wave) same other phase exponent 1
    rw [horizontalValue]
    simp only [rawNumerator, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [alignCombination, pValue, brValue]
    simp [phaseCoefficient, waveWords]
  · change (↑(rawNumerator same other phase wave scale norm 2) : ℝ) * (2 : ℝ) ^
        scale.vertical_exponent.val / 2520 = phaseCoefficient h k₀ (waveWords wave) same other phase exponent 2
    simp only [rawNumerator, phaseCoefficient, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [physical.vertical_exp, zpow_add₀ baseTwo, chart_square, ← physical.wave_value, ← normValue]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, jetValue, jetInteger]
    ring

theorem phase_coefficient_cosine (h k₀ : ℝ) (n : Fin 2 → ℤ) (cosine sine : kernel.Jets)
    (exponent : ℤ) (axis : Fin 3) :
    phaseCoefficient h k₀ n cosine sine 0#usize exponent axis =
      clearedCoefficient h k₀ n (jetVector (![cosine, sine]) .poloidalValue exponent)
        (jetVector (![cosine, sine]) .poloidalCurvature exponent)
        (jetVector (![cosine, sine]) .transverseValue exponent)
        (jetVector (![cosine, sine]) .transverseGradient exponent) axis 0 := by
  fin_cases axis <;> simp [phaseCoefficient, clearedCoefficient, phaseSign, phaseTurn_apply,
    jetVector, div_eq_mul_inv, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem phase_coefficient_sine (h k₀ : ℝ) (n : Fin 2 → ℤ) (cosine sine : kernel.Jets)
    (exponent : ℤ) (axis : Fin 3) :
    phaseCoefficient h k₀ n sine cosine 1#usize exponent axis =
      clearedCoefficient h k₀ n (jetVector (![cosine, sine]) .poloidalValue exponent)
        (jetVector (![cosine, sine]) .poloidalCurvature exponent)
        (jetVector (![cosine, sine]) .transverseValue exponent)
        (jetVector (![cosine, sine]) .transverseGradient exponent) axis 1 := by
  fin_cases axis <;> simp [phaseCoefficient, clearedCoefficient, phaseSign, phaseTurn_apply,
    jetVector, div_eq_mul_inv, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

end
end Navier.FreeSurfaceResponseCurl.Source
