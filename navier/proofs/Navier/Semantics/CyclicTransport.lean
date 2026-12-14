import Navier.Semantics.CyclicFrequencies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Physical upwind rates and their diffusion-advection symbol. -/

namespace Navier.Semantics.CyclicTransport

open HybridModel CyclicSpectrum
open scoped NNReal Fin.IntCast

noncomputable section

/-- Positive spacing and nonnegative diffusivity make both jump rates nonnegative. -/
def coefficients (diffusivity : ℝ≥0) (velocity : ℝ) (spacing : {h : ℝ // 0 < h}) : Coefficients where
  right := ⟨diffusivity / spacing ^ 2 + max velocity 0 / spacing,
    add_nonneg (div_nonneg diffusivity.property (sq_nonneg _))
      (div_nonneg (le_max_right _ _) spacing.property.le)⟩
  left := ⟨diffusivity / spacing ^ 2 + max (-velocity) 0 / spacing,
    add_nonneg (div_nonneg diffusivity.property (sq_nonneg _))
      (div_nonneg (le_max_right _ _) spacing.property.le)⟩
  velocity := velocity

theorem rates_sum (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h}) :
    ((coefficients D v h).right : ℝ) + (coefficients D v h).left =
      2 * D / (h : ℝ) ^ 2 + |v| / h := by
  change ((D : ℝ) / (h : ℝ) ^ 2 + max v 0 / h) +
    ((D : ℝ) / (h : ℝ) ^ 2 + max (-v) 0 / h) = _
  rcases le_total 0 v with positive | negative
  · simp only [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive),
      abs_of_nonneg positive]
    ring
  · simp only [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative),
      abs_of_nonpos negative]
    ring

theorem rates_difference (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h}) :
    ((coefficients D v h).right : ℝ) - (coefficients D v h).left = v / h := by
  change ((D : ℝ) / (h : ℝ) ^ 2 + max v 0 / h) -
    ((D : ℝ) / (h : ℝ) ^ 2 + max (-v) 0 / h) = _
  rcases le_total 0 v with positive | negative
  · simp only [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive)]
    ring
  · simp only [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative)]
    ring

/-- The positive-character observation uses positive advection phase. -/
def continuumSymbol (D : ℝ≥0) (v ω : ℝ) : ℂ := ⟨-(D : ℝ) * ω ^ 2, v * ω⟩

theorem continuumSymbol_re_nonpositive (D : ℝ≥0) (v ω : ℝ) :
    (continuumSymbol D v ω).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) (sq_nonneg _)

variable {cells : ℕ} [NeZero cells]

def meshSpacing (cells : ℕ) [NeZero cells] (length : {L : ℝ // 0 < L}) : {h : ℝ // 0 < h} :=
  ⟨length / cells, div_pos length.property (Nat.cast_pos.mpr (NeZero.pos cells))⟩

def waveNumber (length : {L : ℝ // 0 < L}) (k : ℤ) : ℝ := 2 * Real.pi * k / length

theorem symbol_re (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h})
    (ψ : AddChar (Fin cells) ℂ) {ω : ℝ}
    (phase : ψ 1 = Complex.exp (((h * ω : ℝ) : ℂ) * Complex.I)) :
    (CyclicSpectrum.symbol (coefficients D v h) ψ).re =
      (2 * D / (h : ℝ) ^ 2 + |v| / h) * (Real.cos (h * ω) - 1) := by
  rw [CyclicSpectrum.symbol_re, rates_sum, phase, Complex.exp_ofReal_mul_I_re]

theorem symbol_im (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h})
    (ψ : AddChar (Fin cells) ℂ) {ω : ℝ}
    (phase : ψ 1 = Complex.exp (((h * ω : ℝ) : ℂ) * Complex.I)) :
    (CyclicSpectrum.symbol (coefficients D v h) ψ).im = v / h * Real.sin (h * ω) := by
  rw [CyclicSpectrum.symbol_im, rates_difference, phase, Complex.exp_ofReal_mul_I_im]

theorem mesh_phase (length : {L : ℝ // 0 < L}) (k : ℤ) :
    (meshSpacing cells length : ℝ) * waveNumber length k = 2 * Real.pi * k / cells := by
  have positive := length.property
  dsimp [meshSpacing, waveNumber]
  field_simp

theorem mesh_frequency_phase (length : {L : ℝ // 0 < L}) (k : ℤ) :
    frequency (k : Fin cells) 1 = Complex.exp
      ((((meshSpacing cells length : ℝ) * waveNumber length k : ℝ) : ℂ) * Complex.I) := by
  rw [mesh_phase, frequency_intCast_one]

theorem mesh_rate_lower (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) :
    (2 * D / (length : ℝ) ^ 2) * (cells : ℝ) ^ 2 ≤
      ((coefficients D v (meshSpacing cells length)).right : ℝ) +
        (coefficients D v (meshSpacing cells length)).left := by
  rw [rates_sum]
  have positive := length.property
  have cells_positive : 0 < (cells : ℝ) := Nat.cast_pos.mpr (NeZero.pos cells)
  have identity : (2 * D / (length : ℝ) ^ 2) * (cells : ℝ) ^ 2 =
      2 * D / (meshSpacing cells length : ℝ) ^ 2 := by
    dsimp [meshSpacing]
    field_simp
  rw [identity]
  exact le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (meshSpacing cells length).property.le)

end
end Navier.Semantics.CyclicTransport

/-- info: 'Navier.Semantics.CyclicTransport.rates_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.rates_sum

/-- info: 'Navier.Semantics.CyclicTransport.rates_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.rates_difference

/-- info: 'Navier.Semantics.CyclicTransport.continuumSymbol_re_nonpositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuumSymbol_re_nonpositive

/-- info: 'Navier.Semantics.CyclicTransport.symbol_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.symbol_re

/-- info: 'Navier.Semantics.CyclicTransport.symbol_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.symbol_im

/-- info: 'Navier.Semantics.CyclicTransport.mesh_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_phase

/-- info: 'Navier.Semantics.CyclicTransport.mesh_frequency_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_frequency_phase

/-- info: 'Navier.Semantics.CyclicTransport.mesh_rate_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_rate_lower
