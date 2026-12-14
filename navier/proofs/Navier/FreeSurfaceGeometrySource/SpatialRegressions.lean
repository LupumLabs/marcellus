import Navier.FreeSurfaceGeometrySource.ModeRegressions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A single exact-word cosine mode has zero slopes at the centre and corners
of a period-wide rectangle, while its interior slope is nonzero. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.SpatialRegressions

open free_surface.geometry Arithmetic RealAffine
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable section

private def zeroWords : Array U64 2#usize := Array.make 2#usize [0#u64, 0#u64]
private def cosineWords : Array U64 2#usize := Array.make 2#usize [4589168020290535424#u64, 0#u64]
private def zeroInterval : Interval := {lower := 0#i128, upper := 0#i128}
private def zeroPair : Array Interval 2#usize := Array.make 2#usize [zeroInterval, zeroInterval]
private def cosineInterval : Interval := {lower := 17592186044416#i128, upper := 17592186044416#i128}

def graph : Graph := { FlatRegressions.graph with
  words := { FlatRegressions.graph.words with height := Array.make 3#usize [cosineWords, zeroWords, zeroWords] }
  coefficients := Array.make 3#usize [Array.make 2#usize [cosineInterval, zeroInterval], zeroPair, zeroPair]
  amplitudes := Array.make 3#usize [26388279066624#i128, 0#i128, 0#i128]
  height := 26388279066624#i128
  slope := 26388279066624#i128
}

private theorem value_zero : DecodeWords.wordValue 0#u64 = 0 := by
  norm_num [DecodeWords.wordValue, Words.magnitude, Words.exponent, Words.fraction]

private theorem value_cosine : DecodeWords.wordValue 4589168020290535424#u64 = 1/16 := by
  norm_num [DecodeWords.wordValue, Words.magnitude, Words.exponent, Words.fraction]
  rw [show (4503599627370496 : ℝ) = 2^52 by norm_num, ← pow_add]
  norm_num [pow_succ]

theorem coefficient_cosine (mode : Fin 3) (phase : Fin 2) :
    Meaning.coefficient graph mode phase = if mode = 0 ∧ phase = 0 then 1/16 else 0 := by
  fin_cases mode <;> fin_cases phase <;>
    simp [Meaning.coefficient, graph, zeroWords, cosineWords, Arrays.at3, arrayWord, Array.make,
      value_zero, value_cosine]

theorem wavenumber_one : Meaning.wavenumber graph = 1 := by
  exact ModeRegressions.wavenumber_one

theorem amplitude_bounds : 0 < Real.sqrt 2/16 ∧ Real.sqrt 2/16 ≤ 3/32 := by
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have nonnegative := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

theorem sound : AdmissionGraph.Sound graph := by
  constructor
  · constructor
    · intro mode phase
      fin_cases mode <;> fin_cases phase <;>
        norm_num [graph, zeroWords, cosineWords, Arrays.at3, arrayWord, Array.make, Words.exponent]
    · intro mode phase
      rw [coefficient_cosine]
      fin_cases mode <;> fin_cases phase <;>
        norm_num [graph, zeroPair, zeroInterval, cosineInterval, Arrays.at3, arrayWord, Array.make, Contains, scale, Fin.ext_iff]
    · exact FlatRegressions.sound.decoded.k0_finite
    · exact FlatRegressions.sound.decoded.k0
  · rw [wavenumber_one]
    norm_num
  · intro mode
    fin_cases mode <;> norm_num [graph, Arrays.at3, Array.make]
  · intro mode
    have amplitude : Meaning.amplitude graph mode = if mode = 0 then Real.sqrt 2/16 else 0 := by
      fin_cases mode
      · change Meaning.amplitude graph 0 = Real.sqrt 2/16
        unfold Meaning.amplitude
        apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))).mp
        rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [coefficient_cosine, Fin.ext_iff]
      · norm_num [Meaning.amplitude, coefficient_cosine, Fin.ext_iff]
      · norm_num [Meaning.amplitude, coefficient_cosine, Fin.ext_iff]
    rw [amplitude]
    fin_cases mode <;> norm_num [graph, Arrays.at3, Array.make, scale, Fin.ext_iff]
    exact amplitude_bounds.2
  · norm_num [graph, Arrays.at3, Array.make]
  · norm_num [graph]
  · norm_num [graph]
  · norm_num [graph]
  · rw [wavenumber_one]
    norm_num [graph, Arrays.at3, Array.make]

theorem height_formula (x y : ℝ) : Meaning.height graph x y = Real.sqrt 2/16*Real.cos x := by
  norm_num [Meaning.height, Meaning.modeHeight, coefficient_cosine, Meaning.angle, wavenumber_one,
    Meaning.wave, Arrays.at3, free_surface.response.WAVES, arrayWord, Array.make, Fin.ext_iff]
  ring

theorem slope_formula (x y : ℝ) :
    Meaning.slope graph 0 x y = -(Real.sqrt 2/16*Real.sin x) ∧ Meaning.slope graph 1 x y = 0 := by
  constructor
  · norm_num [Meaning.slope, Meaning.modeSlope, coefficient_cosine, Meaning.angle, wavenumber_one,
      Meaning.wave, Arrays.at3, free_surface.response.WAVES, arrayWord, Array.make, Fin.ext_iff]
    ring
  · norm_num [Meaning.slope, Meaning.modeSlope, coefficient_cosine, Meaning.angle, wavenumber_one,
      Meaning.wave, Arrays.at3, free_surface.response.WAVES, arrayWord, Array.make, Fin.ext_iff]

theorem centre_and_corner_slopes_zero (y : ℝ) :
    Meaning.slope graph 0 0 y = 0 ∧ Meaning.slope graph 0 Real.pi y = 0 ∧
      Meaning.slope graph 0 (2*Real.pi) y = 0 ∧ ∀ x, Meaning.slope graph 1 x y = 0 := by
  simp [(slope_formula _ _).1, (slope_formula _ _).2]

theorem interior_slope_positive (y : ℝ) : 0 < |Meaning.slope graph 0 (Real.pi/2) y| := by
  rw [(slope_formula _ _).1, Real.sin_pi_div_two, mul_one, abs_neg,
    abs_of_pos amplitude_bounds.1]
  exact amplitude_bounds.1

theorem sampled_zero_is_not_uniform : ¬ ∀ x y, |Meaning.slope graph 0 x y| ≤ 0 := by
  intro purported
  exact (not_le_of_gt (interior_slope_positive 0)) (purported (Real.pi/2) 0)

#print axioms sound
#print axioms height_formula
#print axioms slope_formula
#print axioms centre_and_corner_slopes_zero
#print axioms interior_slope_positive
#print axioms sampled_zero_is_not_uniform

end
end Navier.FreeSurfaceGeometrySource.SpatialRegressions
