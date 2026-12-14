import Navier.Semantics.CyclicFrequencies
import Navier.Semantics.CyclicKernel

/-! Constant modes, coincident neighbors and phase orientation of the cyclic flow. -/

namespace Navier.Semantics.CyclicSpectrumExamples

open Finset HybridModel FieldSampling CyclicSpectrum CoupledAmount
open scoped NNReal

noncomputable section

theorem one_cell_retains_constant_mode (c : Coefficients) (t : ℝ) :
    spectralSum (cells := 1) c t = 1 := by
  simp [spectralSum_frequencies]

theorem two_cells_count_both_neighbors (c : Coefficients) (t : ℝ) :
    spectralSum (cells := 2) c t = 1 + Real.exp (-2 * ((c.right : ℝ) + c.left) * t) := by
  rw [spectralSum_frequencies]
  simp only [Fin.sum_univ_two]
  norm_num
  ring

theorem asymmetric_phase_orientation :
    (symbol ⟨3, 1, 0⟩ (frequency (1 : Fin 4))).re = -4 ∧
      (symbol ⟨3, 1, 0⟩ (frequency (1 : Fin 4))).im = 2 := by
  have angle : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  rw [frequency_symbol_re, frequency_symbol_im]
  norm_num [angle]

theorem stationary_spectrum {cells : ℕ} [NeZero cells] (t : ℝ) :
    spectralSum (cells := cells) ⟨0, 0, 0⟩ t = cells := by
  simp [spectralSum_frequencies]

private def pair : Model 2 Unit where
  transport := ⟨1, 1, 0⟩
  weight j _ := if j = 0 then 1 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_sum _ := by norm_num [Fin.sum_univ_succ]
  inverseVolume := ⟨2, by norm_num⟩
  saturation := 1
  conductance _ _ := 1

private theorem pair_symbol : symbol pair.transport (frequency (1 : Fin 2)) = -4 := by
  apply Complex.ext
  · rw [frequency_symbol_re]
    norm_num [pair]
  · rw [frequency_symbol_im]
    norm_num [pair]

theorem nodal_two_cell_response (t : ℝ) :
    pair.responseKernel () () t = 1 + Real.exp (-4 * t) := by
  have formula := evolve_formula pair.transport t (fun j => pair.weight j ()) 0
  rw [← Equiv.sum_comp frequency, Fin.sum_univ_two] at formula
  simp only [frequency_zero, symbol_zero, pair_symbol] at formula
  have coefficient_one (ψ : AddChar (Fin 2) ℂ) :
      coefficient ψ (fun j => pair.weight j ()) = 1 := by
    simp [coefficient_apply, pair]
  simp only [coefficient_one] at formula
  rw [show (t : ℂ) * -4 = ((-4 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp] at formula
  have real_formula := congrArg Complex.re formula
  norm_num [Complex.mul_re, pair, -Complex.ofReal_exp] at real_formula
  simp only [Model.responseKernel, FieldSampling.sample, pair, Fin.sum_univ_two]
  norm_num
  linarith

theorem nodal_two_cell_bound_is_sharp {t : ℝ} (time : 0 ≤ t) :
    |pair.responseKernel () () t| = pair.spectralEnvelope t := by
  rw [abs_of_nonneg (pair.responseKernel_nonnegative () () time), nodal_two_cell_response,
    Model.spectralEnvelope, two_cells_count_both_neighbors]
  norm_num [pair]

end
end Navier.Semantics.CyclicSpectrumExamples

/-- info: 'Navier.Semantics.CyclicSpectrumExamples.one_cell_retains_constant_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrumExamples.one_cell_retains_constant_mode

/-- info: 'Navier.Semantics.CyclicSpectrumExamples.two_cells_count_both_neighbors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrumExamples.two_cells_count_both_neighbors

/-- info: 'Navier.Semantics.CyclicSpectrumExamples.asymmetric_phase_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrumExamples.asymmetric_phase_orientation

/-- info: 'Navier.Semantics.CyclicSpectrumExamples.stationary_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrumExamples.stationary_spectrum

/-- info: 'Navier.Semantics.CyclicSpectrumExamples.nodal_two_cell_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrumExamples.nodal_two_cell_response

/-- info: 'Navier.Semantics.CyclicSpectrumExamples.nodal_two_cell_bound_is_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrumExamples.nodal_two_cell_bound_is_sharp
