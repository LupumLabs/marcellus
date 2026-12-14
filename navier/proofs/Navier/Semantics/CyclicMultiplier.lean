import Navier.Semantics.CyclicConsistency
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform-in-time comparison of discrete and continuum modal transport. -/

namespace Navier.Semantics.CyclicTransport

open CyclicSpectrum
open Filter
open scoped NNReal Fin.IntCast Topology

noncomputable section

theorem exp_leftHalfPlane {z w : ℂ} (hz : z.re ≤ 0) (hw : w.re ≤ 0) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖z - w‖ := by
  have bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp) (s := {z : ℂ | z.re ≤ 0}) (C := 1)
    (fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hx)
    (convex_halfSpace_re_le 0) hw hz
  simpa only [one_mul] using bound

private theorem exp_scaled_distance {z w : ℂ} (hz : z.re ≤ 0) (hw : w.re ≤ 0)
    {t : ℝ} (time : 0 ≤ t) :
    ‖Complex.exp ((t : ℂ) * z) - Complex.exp ((t : ℂ) * w)‖ ≤ t * ‖z - w‖ := by
  have left : ((t : ℂ) * z).re ≤ 0 := by
    simpa using mul_nonpos_of_nonneg_of_nonpos time hz
  have right : ((t : ℂ) * w).re ≤ 0 := by
    simpa using mul_nonpos_of_nonneg_of_nonpos time hw
  have bound := exp_leftHalfPlane left right
  simpa only [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg time] using bound

variable {cells : ℕ} [NeZero cells]

theorem multiplier_error (D : ℝ≥0) (v : ℝ) (h : {h : ℝ // 0 < h})
    (ψ : AddChar (Fin cells) ℂ) {ω : ℝ}
    (phase : ψ 1 = Complex.exp (((h * ω : ℝ) : ℂ) * Complex.I))
    (resolved : |(h : ℝ) * ω| ≤ 1) {t : ℝ} (time : 0 ≤ t) :
    ‖Complex.exp ((t : ℂ) * CyclicSpectrum.symbol (coefficients D v h) ψ) -
      Complex.exp ((t : ℂ) * continuumSymbol D v ω)‖ ≤ t * symbolError D v h ω :=
  (exp_scaled_distance (symbol_re_nonpositive _ _) (continuumSymbol_re_nonpositive _ _ _) time).trans
    (mul_le_mul_of_nonneg_left (symbol_error D v h ψ phase resolved) time)

theorem mesh_multiplier_error (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (k : ℤ)
    (resolved : |2 * Real.pi * k / (cells : ℝ)| ≤ 1)
    {t T : ℝ} (time : t ∈ Set.Icc 0 T) :
    ‖Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
        (coefficients D v (meshSpacing cells length)) (frequency (k : Fin cells))) -
      Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ ≤
      T * symbolError D v (meshSpacing cells length) (waveNumber length k) := by
  apply (multiplier_error D v (meshSpacing cells length) (frequency (k : Fin cells))
    (mesh_frequency_phase length k) (by rwa [mesh_phase]) time.1).trans
  exact mul_le_mul_of_nonneg_right time.2 (symbolError_nonnegative _ _ _ _)

theorem mesh_spacing_tendsto_zero (length : {L : ℝ // 0 < L}) :
    Tendsto (fun n : ℕ => (meshSpacing (n + 1) length : ℝ)) atTop (𝓝 0) := by
  simpa only [meshSpacing, Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (length : ℝ)

theorem mesh_symbolError_limit (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (ω : ℝ) :
    Tendsto (fun n : ℕ => symbolError D v (meshSpacing (n + 1) length) ω) atTop (𝓝 0) := by
  have spacing := mesh_spacing_tendsto_zero length
  have quadratic := spacing.pow 2
  have diffusion := (quadratic.const_mul ((5 / 48 : ℝ) * D)).mul_const (ω ^ 4)
  have drift := (((spacing.const_mul |v|).mul_const (ω ^ 2)).div_const 2)
  have phase := (quadratic.const_mul ((7 / 32 : ℝ) * |v|)).mul_const (|ω| ^ 3)
  simpa only [symbolError, zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul, zero_div, add_zero] using
    (diffusion.add drift).add phase

/-- Each fixed signed mode converges uniformly on a bounded time window. -/
theorem mesh_multiplier_uniform (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (k : ℤ) (T : ℝ≥0) {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
          (coefficients D v (meshSpacing (n + 1) length)) (frequency (k : Fin (n + 1)))) -
        Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ < ε := by
  have angle : Tendsto (fun n : ℕ => |(meshSpacing (n + 1) length : ℝ) * waveNumber length k|)
      atTop (𝓝 0) := by
    simpa only [zero_mul, abs_zero] using ((mesh_spacing_tendsto_zero length).mul_const (waveNumber length k)).abs
  have error : Tendsto (fun n : ℕ => (T : ℝ) * symbolError D v
      (meshSpacing (n + 1) length) (waveNumber length k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (mesh_symbolError_limit D v length (waveNumber length k)).const_mul (T : ℝ)
  have resolved := (tendsto_order.mp angle).2 1 (by norm_num)
  have small := (tendsto_order.mp error).2 ε tolerance
  filter_upwards [resolved, small] with n hn he
  intro t ht
  apply lt_of_le_of_lt _ he
  apply (multiplier_error D v (meshSpacing (n + 1) length) (frequency (k : Fin (n + 1)))
    (mesh_frequency_phase length k) hn.le ht.1).trans
  exact mul_le_mul_of_nonneg_right ht.2 (symbolError_nonnegative _ _ _ _)

/-- A fixed finite Fourier truncation converges uniformly, before estimating its omitted tail. -/
theorem mesh_modes_uniform (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (modes : Finset ℤ) (T : ℝ≥0) {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(∑ k ∈ modes, Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
          (coefficients D v (meshSpacing (n + 1) length)) (frequency (k : Fin (n + 1))))) -
        ∑ k ∈ modes, Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ < ε := by
  induction modes using Finset.induction_on generalizing ε with
  | empty => exact Filter.Eventually.of_forall (fun _ _ _ => by simpa using tolerance)
  | @insert k modes absent ih =>
    have half : 0 < ε / 2 := by positivity
    filter_upwards [mesh_multiplier_uniform D v length k T half, ih half] with n hk hs
    intro t ht
    rw [Finset.sum_insert absent, Finset.sum_insert absent, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [add_lt_add (hk t ht) (hs t ht)])

end
end Navier.Semantics.CyclicTransport

/-- info: 'Navier.Semantics.CyclicTransport.multiplier_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.multiplier_error

/-- info: 'Navier.Semantics.CyclicTransport.mesh_multiplier_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_multiplier_error

/-- info: 'Navier.Semantics.CyclicTransport.mesh_symbolError_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_symbolError_limit

/-- info: 'Navier.Semantics.CyclicTransport.mesh_multiplier_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_multiplier_uniform

/-- info: 'Navier.Semantics.CyclicTransport.mesh_modes_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_modes_uniform

/-- info: 'Navier.Semantics.CyclicTransport.exp_leftHalfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.exp_leftHalfPlane

/-- info: 'Navier.Semantics.CyclicTransport.mesh_spacing_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_spacing_tendsto_zero
