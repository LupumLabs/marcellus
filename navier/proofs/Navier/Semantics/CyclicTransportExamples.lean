import Navier.Semantics.CyclicMultiplier
import Navier.Semantics.CyclicStencilSmoothing

/-! Physical scaling, drift direction and fixed-mode transport convergence. -/

namespace Navier.Semantics.CyclicTransportExamples

open HybridModel FieldSampling CyclicSpectrum CyclicTransport CoupledAmount
open scoped NNReal Fin.IntCast Topology

noncomputable section

private def quarter : {h : ℝ // 0 < h} := ⟨1 / 4, by norm_num⟩

theorem drift_reverses_jump_rates :
    ((coefficients 1 2 quarter).right : ℝ) = 24 ∧
    ((coefficients 1 2 quarter).left : ℝ) = 16 ∧
    ((coefficients 1 (-2) quarter).right : ℝ) = 16 ∧
      ((coefficients 1 (-2) quarter).left : ℝ) = 24 := by
  have forward_sum := rates_sum 1 2 quarter
  have forward_difference := rates_difference 1 2 quarter
  have backward_sum := rates_sum 1 (-2) quarter
  have backward_difference := rates_difference 1 (-2) quarter
  norm_num [quarter] at forward_sum forward_difference backward_sum backward_difference
  dsimp only [quarter]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem positive_observation_phase :
    (CyclicSpectrum.symbol (coefficients 1 2 quarter) (frequency (1 : Fin 4))).re = -40 ∧
    (CyclicSpectrum.symbol (coefficients 1 2 quarter) (frequency (1 : Fin 4))).im = 8 := by
  rw [frequency_symbol_re, frequency_symbol_im, rates_sum, rates_difference]
  have angle : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  norm_num [quarter, angle]

theorem negative_integer_phase :
    (frequency ((-1 : ℤ) : Fin 4) 1).im = -1 := by
  rw [frequency_intCast_one, Complex.exp_ofReal_mul_I_im]
  norm_num only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  have angle : 2 * Real.pi * (-1 : ℝ) / (4 : ℝ) = -(Real.pi / 2) := by ring
  rw [angle]
  norm_num

theorem diffusion_error_is_quadratic {cells : ℕ} [NeZero cells] (D : ℝ≥0)
    (length : {L : ℝ // 0 < L}) (k : ℤ)
    (resolved : |2 * Real.pi * k / (cells : ℝ)| ≤ 1) :
    ‖CyclicSpectrum.symbol (coefficients D 0 (meshSpacing cells length)) (frequency (k : Fin cells)) -
      continuumSymbol D 0 (waveNumber length k)‖ ≤
      (5 / 48 : ℝ) * D * (meshSpacing cells length : ℝ) ^ 2 * (waveNumber length k) ^ 4 := by
  simpa only [symbolError, abs_zero, mul_zero, zero_mul, zero_div, add_zero] using
    symbol_error D 0 (meshSpacing cells length) (frequency (k : Fin cells))
      (mesh_frequency_phase length k) (by rwa [mesh_phase])

theorem pure_advection_damps_nonconstant_mode :
    (CyclicSpectrum.symbol (coefficients 0 2 quarter) (frequency (1 : Fin 4))).re = -8 := by
  rw [frequency_symbol_re, rates_sum]
  have angle : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  norm_num [quarter, angle]

theorem zero_mode_exact {cells : ℕ} [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (t : ℝ) :
    Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
        (coefficients D v (meshSpacing cells length)) (frequency (0 : Fin cells))) =
      Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length 0)) := by
  have zero : continuumSymbol D v (waveNumber length 0) = 0 := by
    apply Complex.ext <;> simp [continuumSymbol, waveNumber]
  simp [frequency_zero, symbol_zero, zero]

theorem zero_time_exact {cells : ℕ} [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (k : ℤ) :
    ‖Complex.exp ((0 : ℂ) * CyclicSpectrum.symbol
        (coefficients D v (meshSpacing cells length)) (frequency (k : Fin cells))) -
      Complex.exp ((0 : ℂ) * continuumSymbol D v (waveNumber length k))‖ = 0 := by simp

private def nodal (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) : Model cells Unit where
  transport := coefficients D v (meshSpacing cells length)
  weight j _ := if j = 0 then 1 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨cells / length, div_pos (Nat.cast_pos.mpr (NeZero.pos cells)) length.property⟩
  saturation := 1
  conductance _ _ := 1

theorem physical_mesh_scaling (cells : ℕ) [NeZero cells] (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) :
    (nodal cells D v length).DiffusiveScaling (2 * D / (length : ℝ) ^ 2)
      ⟨1 / length, div_nonneg (by norm_num) length.property.le⟩ := by
  have positive := length.property
  constructor
  · positivity
  · exact mesh_rate_lower D v length
  · change (cells : ℝ) / length ≤ (1 / (length : ℝ)) * cells
    exact le_of_eq (by ring)

theorem signed_band_converges (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (T : ℝ≥0) {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(∑ k ∈ ({-1, 0, 1} : Finset ℤ), Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
          (coefficients D v (meshSpacing (n + 1) length)) (frequency (k : Fin (n + 1))))) -
        ∑ k ∈ ({-1, 0, 1} : Finset ℤ), Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ < ε :=
  mesh_modes_uniform D v length {-1, 0, 1} T tolerance

end
end Navier.Semantics.CyclicTransportExamples

/-- info: 'Navier.Semantics.CyclicTransportExamples.drift_reverses_jump_rates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.drift_reverses_jump_rates

/-- info: 'Navier.Semantics.CyclicTransportExamples.positive_observation_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.positive_observation_phase

/-- info: 'Navier.Semantics.CyclicTransportExamples.negative_integer_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.negative_integer_phase

/-- info: 'Navier.Semantics.CyclicTransportExamples.diffusion_error_is_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.diffusion_error_is_quadratic

/-- info: 'Navier.Semantics.CyclicTransportExamples.pure_advection_damps_nonconstant_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.pure_advection_damps_nonconstant_mode

/-- info: 'Navier.Semantics.CyclicTransportExamples.zero_mode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.zero_mode_exact

/-- info: 'Navier.Semantics.CyclicTransportExamples.zero_time_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.zero_time_exact

/-- info: 'Navier.Semantics.CyclicTransportExamples.physical_mesh_scaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.physical_mesh_scaling

/-- info: 'Navier.Semantics.CyclicTransportExamples.signed_band_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransportExamples.signed_band_converges
