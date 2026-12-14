import Navier.Semantics.CyclicStencilSmoothing

/-! Collocated filtering at nodes, midpoints, wrapped cells and degenerate meshes. -/

namespace Navier.Semantics.CyclicStencilExamples

open Finset HybridModel FieldSampling CyclicSpectrum CoupledAmount
open scoped NNReal

noncomputable section

theorem constant_mode_unfiltered {cells : ℕ} [NeZero cells] (i : Fin cells) (fraction : ℝ) :
    Complex.normSq (coefficient (0 : AddChar (Fin cells) ℂ)
      (Pi.single i (1 - fraction) + Pi.single (finRotate cells i) fraction)) = 1 := by
  rw [adjacent_normSq]
  simp

theorem nodal_unfiltered {cells : ℕ} [NeZero cells] (ψ : AddChar (Fin cells) ℂ) (i : Fin cells) :
    Complex.normSq (coefficient ψ (Pi.single i 1)) = 1 := by
  rw [coefficient_single]
  simp [Complex.normSq_eq_norm_sq]

theorem one_cell_coincident_neighbors (ψ : AddChar (Fin 1) ℂ) (fraction : ℝ) :
    Complex.normSq (coefficient ψ
      (Pi.single 0 (1 - fraction) + Pi.single (finRotate 1 0) fraction)) = 1 := by
  rw [adjacent_normSq, show (1 : Fin 1) = 0 from rfl]
  simp

theorem midpoint_removes_nyquist :
    Complex.normSq (coefficient (frequency (1 : Fin 2))
      (Pi.single 0 (1 - (1 / 2 : ℝ)) + Pi.single (finRotate 2 0) (1 / 2 : ℝ))) = 0 := by
  rw [adjacent_normSq, frequency_one, Complex.exp_ofReal_mul_I_re]
  norm_num

theorem seam_same_fraction (k : Fin 4) (fraction : ℝ) :
    Complex.normSq (coefficient (frequency k)
      (Pi.single 3 (1 - fraction) + Pi.single (finRotate 4 3) fraction)) =
    Complex.normSq (coefficient (frequency k)
      (Pi.single 0 (1 - fraction) + Pi.single (finRotate 4 0) fraction)) := by
  rw [adjacent_normSq, adjacent_normSq]

theorem reflected_mode_error (i : Fin 8) {fraction : ℝ}
    (lower : 0 ≤ fraction) (upper : fraction ≤ 1) :
    1 - Complex.normSq (coefficient (frequency (7 : Fin 8))
      (Pi.single i (1 - fraction) + Pi.single (finRotate 8 i) fraction)) ≤ Real.pi ^ 2 / 64 := by
  have bound := adjacent_frequency_error (7 : Fin 8) i lower upper
  have wrapped : (distance (7 : Fin 8) : ℝ) = 1 := by norm_num [distance]
  rw [wrapped] at bound
  norm_num only [Nat.cast_ofNat, mul_one] at bound
  convert bound using 1
  ring

theorem extrapolation_can_amplify :
    Complex.normSq (coefficient (frequency (1 : Fin 2))
      (Pi.single 0 (1 - (2 : ℝ)) + Pi.single (finRotate 2 0) (2 : ℝ))) = 9 := by
  rw [adjacent_normSq, frequency_one, Complex.exp_ofReal_mul_I_re]
  norm_num

private def midpoint (c : Coefficients) : Model 2 Unit where
  transport := c
  weight _ _ := 1 / 2
  weight_nonneg _ _ := by norm_num
  weight_sum _ := by norm_num
  inverseVolume := ⟨2, by norm_num⟩
  saturation := 1
  conductance _ _ := 1

theorem midpoint_retains_bath_response (c : Coefficients) (t : ℝ) :
    (midpoint c).responseKernel () () t = 1 := by
  simp [Model.responseKernel, midpoint, evolve_constant, sample]

private def deposited (cells : ℕ) [NeZero cells] (position : AddCircle (1 : ℝ)) : Model cells Unit where
  transport := ⟨(cells : ℝ≥0) ^ 2, (cells : ℝ≥0) ^ 2, 0⟩
  weight j _ := deposit (0 : Field cells) ⟨position, 1⟩ j
  weight_nonneg _ _ := deposit_nonnegative _ _ (fun _ => le_rfl) (by norm_num) _
  weight_sum _ := by simpa using deposit_mass (0 : Field cells) ⟨position, 1⟩
  inverseVolume := ⟨cells, Nat.cast_pos.mpr (NeZero.pos cells)⟩
  saturation := 1
  conductance _ _ := 1

theorem deposited_error_away_from_zero (cells : ℕ) [NeZero cells]
    (position : AddCircle (1 : ℝ)) {δ t : ℝ} (positive : 0 < δ) (lag : δ ≤ t) :
    |(deposited cells position).responseKernel () () t -
      cells * evolve (deposited cells position).transport t (Pi.single (0 : Fin cells) 1) 0| ≤
      (Real.pi ^ 2 / (8 * δ * (cells : ℝ) ^ 2)) * smoothingEnvelope 2 1 (δ / 2) := by
  have scaling : (deposited cells position).DiffusiveScaling 2 1 := by
    constructor
    · norm_num
    · change 2 * (cells : ℝ) ^ 2 ≤ (cells : ℝ) ^ 2 + (cells : ℝ) ^ 2
      linarith
    · change (cells : ℝ) ≤ 1 * cells
      simp
  simpa only [deposited, show (4 : ℝ) * 2 = 8 by norm_num] using
    (deposited cells position).selfResponse_deposit_smoothing_on () position rfl scaling positive lag

end
end Navier.Semantics.CyclicStencilExamples

/-- info: 'Navier.Semantics.CyclicStencilExamples.constant_mode_unfiltered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.constant_mode_unfiltered

/-- info: 'Navier.Semantics.CyclicStencilExamples.nodal_unfiltered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.nodal_unfiltered

/-- info: 'Navier.Semantics.CyclicStencilExamples.one_cell_coincident_neighbors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.one_cell_coincident_neighbors

/-- info: 'Navier.Semantics.CyclicStencilExamples.midpoint_removes_nyquist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.midpoint_removes_nyquist

/-- info: 'Navier.Semantics.CyclicStencilExamples.seam_same_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.seam_same_fraction

/-- info: 'Navier.Semantics.CyclicStencilExamples.reflected_mode_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.reflected_mode_error

/-- info: 'Navier.Semantics.CyclicStencilExamples.extrapolation_can_amplify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.extrapolation_can_amplify

/-- info: 'Navier.Semantics.CyclicStencilExamples.midpoint_retains_bath_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.midpoint_retains_bath_response

/-- info: 'Navier.Semantics.CyclicStencilExamples.deposited_error_away_from_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicStencilExamples.deposited_error_away_from_zero
