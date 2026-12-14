import Navier.FreeSurfaceGeometrySource.Clearance

/-! Exact-word flat controls for nonunit two-axis rays, closed bracket contact,
and the open positive-parameter escape domain. No native evaluation is assumed. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.FlatRegressions

open free_surface.geometry Arithmetic RealAffine Clearance
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable section

private def zeroInterval : Interval := { lower := 0#i128, upper := 0#i128 }
private def zeroPair : Array Interval 2#usize := Array.make 2#usize [zeroInterval, zeroInterval]
private def zeroWords : Array U64 2#usize := Array.make 2#usize [0#u64, 0#u64]

def graph : Graph := {
  words := {height := Array.make 3#usize [zeroWords, zeroWords, zeroWords], k0 := 4607182418800017408#u64}
  source := none
  coefficients := Array.make 3#usize [zeroPair, zeroPair, zeroPair]
  k0 := {lower := 281474976710656#i128, upper := 281474976710656#i128}
  amplitudes := Array.make 3#usize [0#i128, 0#i128, 0#i128]
  height := 0#i128
  slope := 0#i128
}

private theorem value_zero : DecodeWords.wordValue 0#u64 = 0 := by
  norm_num [DecodeWords.wordValue, Words.magnitude, Words.exponent, Words.fraction]

private theorem value_one : DecodeWords.wordValue 4607182418800017408#u64 = 1 := by
  norm_num [DecodeWords.wordValue, Words.magnitude, Words.exponent, Words.fraction]
  rw [show (4503599627370496 : ℝ) = 2^52 by norm_num, ← pow_add]
  norm_num

theorem coefficient_zero (mode : Fin 3) (phase : Fin 2) : Meaning.coefficient graph mode phase = 0 := by
  fin_cases mode <;> fin_cases phase <;>
    simpa [Meaning.coefficient, graph, zeroWords, Arrays.at3, arrayWord, Array.make] using value_zero

theorem height_zero (x y : ℝ) : Meaning.height graph x y = 0 := by
  simp only [Meaning.height, Meaning.modeHeight, coefficient_zero, zero_mul, add_zero]

theorem sound : AdmissionGraph.Sound graph := by
  constructor
  · constructor
    · intro mode phase
      fin_cases mode <;> fin_cases phase <;>
        norm_num [graph, zeroWords, Arrays.at3, arrayWord, Array.make, Words.exponent]
    · intro mode phase
      rw [coefficient_zero]
      fin_cases mode <;> fin_cases phase <;>
        norm_num [graph, zeroPair, zeroInterval, Arrays.at3, arrayWord, Array.make, Contains]
    · norm_num [graph, Words.exponent]
    · simpa only [Meaning.wavenumber, graph, value_one] using
        (show Contains {lower := 281474976710656#i128, upper := 281474976710656#i128} (1 : ℝ) from by
          norm_num [Contains, scale])
  · simpa only [Meaning.wavenumber, graph, value_one] using (by norm_num : (0 : ℝ) < 1)
  · intro mode
    fin_cases mode <;> norm_num [graph, Arrays.at3, Array.make]
  · intro mode
    have amplitudeZero : Meaning.amplitude graph mode = 0 := by
      norm_num [Meaning.amplitude, coefficient_zero]
    rw [amplitudeZero]
    fin_cases mode <;> norm_num [graph, Arrays.at3, Array.make]
  · norm_num [graph, Arrays.at3, Array.make]
  · norm_num [graph]
  · norm_num [graph]
  · norm_num [graph]
  · norm_num [graph, Arrays.at3, Array.make]

theorem flat_closed_endpoint (u v : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 2, t = 2 ∧
      ∀ s, s < t → 0 < clearance graph 0 0 2 u v (-1) s := by
  have cone : (-1 : ℝ)+((graph.slope.val : ℝ)/scale)*horizontalNorm u v ≤ -1 := by
    norm_num [graph]
  obtain ⟨t, within, _, root, _, earlier⟩ := first_of_transverse_bracket sound 0 0 2 u v (-1) 1 0 2
    (by norm_num) cone (by norm_num) (by norm_num)
    (by norm_num [clearance, height_zero]) (by norm_num [clearance, height_zero])
  have exactContact : t = 2 := by
    simp only [clearance, height_zero] at root
    linarith
  exact ⟨t, within, exactContact, fun s before => (earlier s before).2⟩

theorem flat_exact_contact_escape (u v : ℝ) :
    clearance graph 0 0 0 u v 1 0 = 0 ∧
      ∀ s, 0 < s → s ≤ clearance graph 0 0 0 u v 1 s ∧
        0 < clearance graph 0 0 0 u v 1 s := by
  simpa only [one_mul] using escape_from_contact sound 0 0 0 u v 1 1
    (by simp only [height_zero]) (by norm_num) (by norm_num [graph])

theorem zero_margin_does_not_escape :
    clearance graph 0 0 0 1 1 0 1 = 0 := by
  norm_num [clearance, height_zero]

#print axioms sound
#print axioms flat_closed_endpoint
#print axioms flat_exact_contact_escape
#print axioms zero_margin_does_not_escape

end
end Navier.FreeSurfaceGeometrySource.FlatRegressions
