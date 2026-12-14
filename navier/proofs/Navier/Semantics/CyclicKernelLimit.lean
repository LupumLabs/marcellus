import Navier.Semantics.CyclicTails
import Navier.Semantics.CyclicResponse

/-! Full nodal self-response convergence on compact positive-lag windows. -/

namespace Navier.Semantics.CyclicTransport

open Finset Filter CyclicSpectrum GaussianSeries
open scoped NNReal Fin.IntCast Topology

noncomputable section

/-- Both omitted spectra are controlled independently of the mesh. -/
theorem mesh_spectrum_uniform (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {δ : ℝ} (lag : 0 < δ) (T : ℝ≥0)
    {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc δ T,
      ‖(∑ k : Fin (n + 1), Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
        (coefficients D v (meshSpacing (n + 1) length)) (frequency k))) -
        ∑' k : ℤ, Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ < ε := by
  have length_positive := length.property
  have third : 0 < ε / 3 := by positivity
  have discrete := (tendsto_order.mp (tail_limit
    (a := 8 * (2 * D / (length : ℝ) ^ 2) * δ) (by positivity))).2 (ε / 3) third
  have continuum := (tendsto_order.mp (tail_limit
    (a := (D : ℝ) * (2 * Real.pi / (length : ℝ)) ^ 2 * δ) (by positivity))).2 (ε / 3) third
  obtain ⟨modes, hd, hc⟩ := (discrete.and continuum).exists
  filter_upwards [centeredModes_eventually modes, mesh_modes_uniform D v length modes T third]
    with n included low
  intro t ht
  let fh : ℤ → ℂ := fun k => Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
    (coefficients D v (meshSpacing (n + 1) length)) (frequency (k : Fin (n + 1))))
  let f : ℤ → ℂ := fun k => Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))
  have centered_sum : (∑ k : Fin (n + 1), Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
      (coefficients D v (meshSpacing (n + 1) length)) (frequency k))) =
      ∑ k ∈ centeredModes (n + 1), fh k := by
    rw [sum_centeredModes]
    simp only [fh, centered_cast]
  rw [centered_sum]
  have discrete_tail := mesh_tail_bound (cells := n + 1) D diffusion v length modes lag ht.1
  change ‖∑ k ∈ centeredModes (n + 1) \ modes, fh k‖ ≤ _ at discrete_tail
  rw [sum_sdiff_eq_sub included] at discrete_tail
  have continuum_tail := continuum_tail_bound D diffusion v length modes lag ht.1
  change ‖(∑' k, f k) - ∑ k ∈ modes, f k‖ ≤ _ at continuum_tail
  rw [norm_sub_rev] at continuum_tail
  have finite := low t ⟨lag.le.trans ht.1, ht.2⟩
  have first := dist_triangle (∑ k ∈ centeredModes (n + 1), fh k)
    (∑ k ∈ modes, fh k) (∑' k, f k)
  have second := dist_triangle (∑ k ∈ modes, fh k) (∑ k ∈ modes, f k) (∑' k, f k)
  simp only [dist_eq_norm] at first second
  change ‖(∑ k ∈ modes, fh k) - ∑ k ∈ modes, f k‖ < ε / 3 at finite
  change ‖(∑ k ∈ centeredModes (n + 1), fh k) - ∑' k, f k‖ < ε
  linarith

/-- Unit cross-section normalization. This series is used only at strictly positive lag. -/
def continuumSelfResponse (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (t : ℝ) : ℂ :=
  (length : ℂ)⁻¹ * ∑' k : ℤ, Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))

def nodalSelfResponse (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (t : ℝ) : ℝ :=
  (cells : ℝ) / length * FieldSampling.evolve (coefficients D v (meshSpacing cells length)) t
    (Pi.single (0 : Fin cells) 1) 0

theorem nodalSelfResponse_formula {cells : ℕ} [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (t : ℝ) :
    (nodalSelfResponse cells D v length t : ℂ) =
      (length : ℂ)⁻¹ * ∑ k : Fin cells, Complex.exp ((t : ℂ) * CyclicSpectrum.symbol
        (coefficients D v (meshSpacing cells length)) (frequency k)) := by
  have cells_nonzero : (cells : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne cells)
  simp only [nodalSelfResponse, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    nodal_evolve_formula]
  field_simp

theorem nodalSelfResponse_uniform (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) {δ : ℝ} (lag : 0 < δ) (T : ℝ≥0)
    {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc δ T,
      ‖(nodalSelfResponse (n + 1) D v length t : ℂ) - continuumSelfResponse D v length t‖ < ε := by
  have length_positive := length.property
  filter_upwards [mesh_spectrum_uniform D diffusion v length lag T
    (show 0 < ε * (length : ℝ) by positivity)] with n hn
  intro t ht
  rw [nodalSelfResponse_formula, continuumSelfResponse, ← mul_sub, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos length_positive]
  have bound := mul_lt_mul_of_pos_left (hn t ht) (inv_pos.mpr length_positive)
  have cancel : (length : ℝ)⁻¹ * (ε * (length : ℝ)) = ε := by
    field_simp
  rwa [cancel] at bound

end
end Navier.Semantics.CyclicTransport


/-- info: 'Navier.Semantics.CyclicTransport.mesh_spectrum_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.mesh_spectrum_uniform

/-- info: 'Navier.Semantics.CyclicTransport.nodalSelfResponse_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.nodalSelfResponse_formula

/-- info: 'Navier.Semantics.CyclicTransport.nodalSelfResponse_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.nodalSelfResponse_uniform
