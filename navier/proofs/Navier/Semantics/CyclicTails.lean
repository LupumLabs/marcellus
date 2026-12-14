import Navier.Semantics.CyclicCentered
import Navier.Semantics.CyclicMultiplier
import Navier.Semantics.GaussianSeries

/-! Mesh-uniform spectral tails for strictly positive observation lags. -/

namespace Navier.Semantics.CyclicTransport

open Finset CyclicSpectrum GaussianSeries
open scoped NNReal Fin.IntCast

noncomputable section

variable {cells : ℕ} [NeZero cells]

theorem mesh_multiplier_gaussian (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    {δ t : ℝ} (lag : 0 ≤ δ) (time : δ ≤ t) {k : ℤ} (mode : k ∈ centeredModes cells) :
    ‖Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
      (coefficients D v (meshSpacing cells length)) (frequency (k : Fin cells)))‖ ≤
      envelope (8 * (2 * D / (length : ℝ) ^ 2) * δ) k := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp mode
  rw [centered_cast, Complex.norm_exp]
  have real_part : ((t : ℂ) * CyclicSpectrum.symbol
      (coefficients D v (meshSpacing cells length)) (frequency j)).re =
      t * (((coefficients D v (meshSpacing cells length)).right : ℝ) +
        (coefficients D v (meshSpacing cells length)).left) *
        (Real.cos (2 * Real.pi * j.val / cells) - 1) := by
    simp [frequency_symbol_re, mul_assoc]
  rw [real_part]
  have bound := frequency_decay (coefficients D v (meshSpacing cells length))
    (show 0 ≤ 2 * (D : ℝ) / (length : ℝ) ^ 2 by positivity) (lag.trans time)
    (mesh_rate_lower D v length) j
  apply bound.trans
  have square : (distance j : ℝ) ^ 2 = (centered j : ℝ) ^ 2 := by
    rw [← centered_distance]
    have integer : ((centered j).natAbs : ℤ) ^ 2 = centered j ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) integer
  rw [square]
  apply Real.exp_le_exp.mpr
  have coefficient : 0 ≤ 8 * (2 * (D : ℝ) / (length : ℝ) ^ 2) * (centered j : ℝ) ^ 2 := by
    positivity
  have scaled := mul_le_mul_of_nonneg_left time coefficient
  nlinarith

theorem continuum_multiplier_gaussian (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    {δ t : ℝ} (time : δ ≤ t) (k : ℤ) :
    ‖Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ ≤
      envelope ((D : ℝ) * (2 * Real.pi / (length : ℝ)) ^ 2 * δ) k := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have coefficient : 0 ≤ (D : ℝ) * (2 * Real.pi / (length : ℝ)) ^ 2 * (k : ℝ) ^ 2 := by
    positivity
  have scaled := mul_le_mul_of_nonneg_left time coefficient
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    continuumSymbol, waveNumber]
  rw [show (2 * Real.pi * (k : ℝ) / (length : ℝ)) ^ 2 =
    (2 * Real.pi / (length : ℝ)) ^ 2 * (k : ℝ) ^ 2 by ring]
  nlinarith

theorem mesh_tail_bound (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (modes : Finset ℤ) {δ t : ℝ}
    (lag : 0 < δ) (time : δ ≤ t) :
    ‖∑ k ∈ centeredModes cells \ modes, Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
      (coefficients D v (meshSpacing cells length)) (frequency (k : Fin cells)))‖ ≤
      tail (8 * (2 * D / (length : ℝ) ^ 2) * δ) modes := by
  have length_positive := length.property
  apply norm_sum_le_tail (by positivity) modes _ sdiff_disjoint _
  intro k hk
  exact mesh_multiplier_gaussian D v length lag.le time (mem_sdiff.mp hk).1

theorem continuum_summable (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {t : ℝ} (time : 0 < t) :
    Summable (fun k : ℤ => Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))) := by
  have length_positive := length.property
  exact (envelope_summable (a := (D : ℝ) * (2 * Real.pi / (length : ℝ)) ^ 2 * t)
    (by positivity)).of_norm_bounded (continuum_multiplier_gaussian D v length le_rfl)

theorem continuum_tail_bound (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (modes : Finset ℤ) {δ t : ℝ}
    (lag : 0 < δ) (time : δ ≤ t) :
    ‖(∑' k : ℤ, Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))) -
      ∑ k ∈ modes, Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ ≤
      tail ((D : ℝ) * (2 * Real.pi / (length : ℝ)) ^ 2 * δ) modes := by
  have length_positive := length.property
  exact norm_tsum_sub_sum_le_tail (by positivity) modes _ (continuum_multiplier_gaussian D v length time)

end
end Navier.Semantics.CyclicTransport


/-- info: 'Navier.Semantics.CyclicTransport.mesh_multiplier_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_multiplier_gaussian

/-- info: 'Navier.Semantics.CyclicTransport.continuum_multiplier_gaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuum_multiplier_gaussian

/-- info: 'Navier.Semantics.CyclicTransport.mesh_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_tail_bound

/-- info: 'Navier.Semantics.CyclicTransport.continuum_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuum_summable

/-- info: 'Navier.Semantics.CyclicTransport.continuum_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.continuum_tail_bound
