import Mhd.NativeCt.CompatibleInductionBand

/-!
# Uniform native CT cutoff controls

The unit-spacing symbols distinguish mixed Nyquist bins from the pure axial
Nyquist bin. An axial mode retains signed exchange on the resolved side,
where its exchange and reduced damping ratios vanish toward the cutoff.
-/

namespace Mhd.NativeCtCutoffControls

open Mhd.CompatibleInductionBand (differenceSymbol dot exchangeSymbol reducedDamping)
open scoped Topology

/-- An axial wavevector with only its x component nonzero. -/
def axial (θ : ℝ) : Fin 3 → ℝ := ![θ, 0, 0]

theorem axial_coefficients (θ : ℝ) (v : Fin 3 → ℝ) :
    dot (axial θ) v = θ * v 0 ∧
    dot (exchangeSymbol (axial θ) (fun _ => 1)) v = Real.sin θ * v 0 ∧
    let d := differenceSymbol (axial θ) (fun _ => 1)
    dot d d = (2 * Real.sin (θ / 2)) ^ 2 := by
  simp [axial, dot, Fin.sum_univ_three, exchangeSymbol, differenceSymbol, pow_two]

/-- At the pure x Nyquist bin the exchange vanishes for every guide field,
while the resistive stiffness is four. -/
theorem pure_nyquist_coefficients (v : Fin 3 → ℝ) :
    dot (axial Real.pi) v = Real.pi * v 0 ∧
    dot (exchangeSymbol (axial Real.pi) (fun _ => 1)) v = 0 ∧
    let d := differenceSymbol (axial Real.pi) (fun _ => 1)
    dot d d = 4 := by
  have h := axial_coefficients Real.pi v
  norm_num at h
  exact h

/-- For the mixed bin the y guide component supplies the exchange even though
the x component of the wave is alternating. -/
theorem mixed_nyquist_coefficients (v : Fin 3 → ℝ) :
    let k : Fin 3 → ℝ := ![Real.pi, Real.pi / 2, 0]
    dot k v = Real.pi * v 0 + (Real.pi / 2) * v 1 ∧
    dot (exchangeSymbol k (fun _ => 1)) v = v 1 ∧
    let d := differenceSymbol k (fun _ => 1)
    dot d d = 6 := by
  have hQuarter : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hSin : 2 * Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 := by
    rw [hQuarter, Real.sin_pi_div_four]
    ring
  norm_num [dot, Fin.sum_univ_three, exchangeSymbol, differenceSymbol, hSin,
    Real.sin_pi_div_two, ← pow_two, Real.sq_sqrt, Matrix.cons_val_two]

/-- On the resolved positive axial branch, the sign of the exchange is the
sign of the axial guide component. -/
theorem axial_resolved_sign {θ : ℝ} (h₀ : 0 < θ) (hπ : θ < Real.pi) (v : Fin 3 → ℝ) :
    let exchange := dot (exchangeSymbol (axial θ) (fun _ => 1)) v
    (0 < exchange ↔ 0 < v 0) ∧ (exchange < 0 ↔ v 0 < 0) := by
  dsimp only
  rw [(axial_coefficients θ v).2.1]
  have hSin := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  refine ⟨mul_pos_iff_of_pos_left hSin, ?_⟩
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ hSin : Real.sin θ * v 0 < Real.sin θ * 0 ↔ v 0 < 0)

/-- The last positive bin below Nyquist lies in the signed range for either grid parity. -/
theorem highest_non_nyquist_angle {n : ℕ} (hn : 3 ≤ n) :
    let m := (n - 1) / 2
    let θ := 2 * Real.pi * (m : ℝ) / (n : ℝ)
    0 < θ ∧ θ < Real.pi := by
  dsimp only
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM : (0 : ℝ) < ((n - 1) / 2 : ℕ) := by exact_mod_cast (by omega : 0 < (n - 1) / 2)
  have hBelow : 2 * (((n - 1) / 2 : ℕ) : ℝ) < n := by
    exact_mod_cast (by omega : 2 * ((n - 1) / 2) < n)
  refine ⟨by positivity, (div_lt_iff₀ hN).2 ?_⟩
  nlinarith only [mul_lt_mul_of_pos_left hBelow Real.pi_pos]

theorem axial_exchange_ratio {θ : ℝ} (hθ : θ ≠ 0) (v : Fin 3 → ℝ) (hv : v 0 ≠ 0) :
    dot (exchangeSymbol (axial θ) (fun _ => 1)) v / dot (axial θ) v =
      Real.sinc θ := by
  obtain ⟨hPhysical, hExchange, _⟩ := axial_coefficients θ v
  rw [hPhysical, hExchange, Real.sinc_of_ne_zero hθ, mul_div_mul_right _ _ hv]

theorem axial_reduced_ratio {θ : ℝ} (h₀ : 0 < θ) (hπ : θ ≤ Real.pi)
    (v : Fin 3 → ℝ) (hv : v 0 ≠ 0) :
    let d := differenceSymbol (axial θ) (fun _ => 1)
    reducedDamping (dot (exchangeSymbol (axial θ) (fun _ => 1)) v) (dot d d) /
      reducedDamping (dot (axial θ) v) (θ ^ 2) = Real.cos (θ / 2) ^ 2 := by
  obtain ⟨hPhysical, hExchange, hStiffness⟩ := axial_coefficients θ v
  have hSin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos h₀) (by linarith [Real.pi_pos])
  have hDouble : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, show 2 * (θ / 2) = θ by ring]
  dsimp only at hStiffness ⊢
  rw [hPhysical, hExchange, hStiffness, hDouble]
  unfold reducedDamping
  field_simp [h₀.ne', hSin.ne', hv]

theorem axial_cutoff_limits :
    Filter.Tendsto Real.sinc (𝓝[<] Real.pi) (𝓝 0) ∧
    Filter.Tendsto (fun θ : ℝ => Real.cos (θ / 2) ^ 2) (𝓝[<] Real.pi) (𝓝 0) := by
  have hSinc : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  have hCos : Continuous (fun θ : ℝ => Real.cos (θ / 2) ^ 2) := by fun_prop
  constructor
  · simpa only [hSinc] using
      (Real.continuous_sinc.tendsto Real.pi).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
  · simpa [Real.cos_pi_div_two] using
      (hCos.tendsto Real.pi).mono_left (nhdsWithin_le_nhds (s := Set.Iio Real.pi))

end Mhd.NativeCtCutoffControls
