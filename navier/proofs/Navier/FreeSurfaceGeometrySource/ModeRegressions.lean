import Navier.FreeSurfaceGeometrySource.FlatRegressions

/-! Original-word controls for both normalised quadratures and the (1,2)
wavevector. These exact graph records satisfy the semantic admission invariant;
no native constructor execution or floating comparison is asserted. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.ModeRegressions

open free_surface.geometry Arithmetic RealAffine
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable section

private def zeroWords : Array U64 2#usize := Array.make 2#usize [0#u64, 0#u64]
private def pairWords : Array U64 2#usize := Array.make 2#usize [4580160821035794432#u64, 4580160821035794432#u64]
private def zeroInterval : Interval := {lower := 0#i128, upper := 0#i128}
private def zeroPair : Array Interval 2#usize := Array.make 2#usize [zeroInterval, zeroInterval]
private def pairInterval : Interval := {lower := 4398046511104#i128, upper := 4398046511104#i128}

def pairGraph : Graph := { FlatRegressions.graph with
  words := { FlatRegressions.graph.words with height := Array.make 3#usize [zeroWords, zeroWords, pairWords] }
  coefficients := Array.make 3#usize [zeroPair, zeroPair, Array.make 2#usize [pairInterval, pairInterval]]
  amplitudes := Array.make 3#usize [0#i128, 0#i128, 8796093022208#i128]
  height := 8796093022208#i128
  slope := 26388279066624#i128
}

private theorem value_zero : DecodeWords.wordValue 0#u64 = 0 := by
  norm_num [DecodeWords.wordValue, Words.magnitude, Words.exponent, Words.fraction]

private theorem value_pair : DecodeWords.wordValue 4580160821035794432#u64 = 1/64 := by
  norm_num [DecodeWords.wordValue, Words.magnitude, Words.exponent, Words.fraction]
  rw [show (4503599627370496 : ℝ) = 2^52 by norm_num, ← pow_add]
  norm_num [pow_succ]

theorem coefficient_pair (mode : Fin 3) (phase : Fin 2) :
    Meaning.coefficient pairGraph mode phase = if mode = 2 then 1/64 else 0 := by
  fin_cases mode <;> fin_cases phase <;>
    simp [Meaning.coefficient, pairGraph, zeroWords, pairWords, Arrays.at3, arrayWord, Array.make,
      value_zero, value_pair]

theorem wavenumber_one : Meaning.wavenumber pairGraph = 1 := by
  change DecodeWords.wordValue 4607182418800017408#u64 = 1
  norm_num [DecodeWords.wordValue, Words.magnitude, Words.exponent, Words.fraction]
  rw [show (4503599627370496 : ℝ) = 2^52 by norm_num, ← pow_add]
  norm_num

theorem pair_sound : AdmissionGraph.Sound pairGraph := by
  constructor
  · constructor
    · intro mode phase
      fin_cases mode <;> fin_cases phase <;>
        norm_num [pairGraph, zeroWords, pairWords, Arrays.at3, arrayWord, Array.make, Words.exponent]
    · intro mode phase
      rw [coefficient_pair]
      fin_cases mode <;> fin_cases phase <;>
        norm_num [pairGraph, zeroPair, zeroInterval, pairInterval, Arrays.at3, arrayWord, Array.make, Contains, scale, Fin.ext_iff]
    · exact FlatRegressions.sound.decoded.k0_finite
    · exact FlatRegressions.sound.decoded.k0
  · rw [wavenumber_one]
    norm_num
  · intro mode
    fin_cases mode <;> norm_num [pairGraph, Arrays.at3, Array.make]
  · intro mode
    have amplitude : Meaning.amplitude pairGraph mode = if mode = 2 then 1/32 else 0 := by
      fin_cases mode <;> norm_num [Meaning.amplitude, coefficient_pair, Fin.ext_iff]
    rw [amplitude]
    fin_cases mode <;> norm_num [pairGraph, Arrays.at3, Array.make, scale, Fin.ext_iff]
  · norm_num [pairGraph, Arrays.at3, Array.make]
  · norm_num [pairGraph]
  · norm_num [pairGraph]
  · norm_num [pairGraph]
  · rw [wavenumber_one]
    norm_num [pairGraph, Arrays.at3, Array.make]

theorem pair_maximum_slopes :
    Meaning.slope pairGraph 0 (-Real.pi/4) 0 = 1/32 ∧
      Meaning.slope pairGraph 1 (-Real.pi/4) 0 = 1/16 := by
  have rootSquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;>
    norm_num [Meaning.slope, Meaning.modeSlope, coefficient_pair, Meaning.angle, wavenumber_one,
      Meaning.wave, Arrays.at3, free_surface.response.WAVES, arrayWord, Array.make,
      show -Real.pi/4 = -(Real.pi/4) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Fin.ext_iff] <;>
    nlinarith only [rootSquare]

theorem zero_budget_rejected : ¬ AdmissionGraph.Sound {pairGraph with slope := 0#i128} := by
  intro purported
  have budget := purported.slope_budget
  have one := wavenumber_one
  change DecodeWords.wordValue 4607182418800017408#u64 = 1 at one
  norm_num [Meaning.wavenumber, pairGraph, FlatRegressions.graph, Arrays.at3, Array.make, one] at budget

theorem missing_wave_component_rejected :
    ¬ AdmissionGraph.Sound {pairGraph with slope := 17592186044416#i128} := by
  intro purported
  have budget := purported.slope_budget
  change Meaning.wavenumber pairGraph *
    (((Arrays.at3 pairGraph.amplitudes 0).val : ℝ)+
      2*(Arrays.at3 pairGraph.amplitudes 1).val+3*(Arrays.at3 pairGraph.amplitudes 2).val) ≤ 17592186044416 at budget
  rw [wavenumber_one] at budget
  norm_num [pairGraph, Arrays.at3, Array.make] at budget

#print axioms pair_sound
#print axioms pair_maximum_slopes
#print axioms zero_budget_rejected
#print axioms missing_wave_component_rejected

end
end Navier.FreeSurfaceGeometrySource.ModeRegressions
