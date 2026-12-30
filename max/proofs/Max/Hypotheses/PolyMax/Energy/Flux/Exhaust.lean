import Max.Hypotheses.PolyMax.Energy.Flux.Radial
import Max.Hypotheses.PolyMax.Energy.Flux.Total

/-! # Exhausting the punctured space

The density can be arbitrary at the sites, a finite null set. Only
a one-sided inequality against nonnegative compact tests is needed
for global integrability.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian
open scoped Real ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f g : Space → ℝ} {m : Fin n → ℝ} {M : ℝ}

theorem exhaust_le (hp : Function.Injective p) (mf : Measurable f)
    (pole : ∀ i, Tendsto (fun x => dist x (p i) * f x) (𝓝[≠] (p i)) (𝓝 (m i)))
    (far : Tendsto (fun x => dist x 0 * f x) (cocompact Space) (𝓝 M))
    (meas : AEStronglyMeasurable g volume)
    (test : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → (∀ x ∈ tsupport φ, ∀ i, x ≠ p i) →
      (∫⁻ x, ENNReal.ofReal (φ x * g x)) ≤ ENNReal.ofReal (∫ x, f x * (Δ φ) x)) :
    (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal (4 * π * ((∑ i, m i) - M)) := by
  obtain ⟨ψ, smooth, pos, le, one, comp, norm⟩ := exists_radial
  let F (t : ℝ) (x : Space) := ENNReal.ofReal (cutoff ψ p t x * g x)
  have hm (t) : AEMeasurable (F t) volume :=
    ((cutoff_smooth smooth p t).continuous.aestronglyMeasurable.mul meas).aemeasurable.ennreal_ofReal
  have lower := lintegral_liminf_le' (u := 𝓝[>] (0:ℝ)) hm
  have lim := ENNReal.tendsto_ofReal (cutoff_limit mf pole far smooth comp one norm)
  refine le_trans ?_ (lower.trans ((liminf_le_liminf ?_).trans_eq lim.liminf_eq))
  · apply lintegral_mono_ae
    have off : ∀ᵐ x : Space, ∀ i, x ≠ p i := ae_all_iff.mpr fun i => volume.ae_ne (p i)
    filter_upwards [off] with x hx
    have c : Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (g x))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_one comp one p x hx] with t ht
      simp [F, ht]
    exact c.liminf_eq.ge
  · filter_upwards [cutoff_good smooth comp pos le one hp] with t ht
    exact test _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

theorem le_exhaust (hp : Function.Injective p) (mf : Measurable f)
    (pole : ∀ i, Tendsto (fun x => dist x (p i) * f x) (𝓝[≠] (p i)) (𝓝 (m i)))
    (far : Tendsto (fun x => dist x 0 * f x) (cocompact Space) (𝓝 M))
    (hg : ∀ x, 0 ≤ g x)
    (test : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → (∀ x ∈ tsupport φ, ∀ i, x ≠ p i) →
      ENNReal.ofReal (∫ x, f x * (Δ φ) x) ≤ ∫⁻ x, ENNReal.ofReal (φ x * g x)) :
    ENNReal.ofReal (4 * π * ((∑ i, m i) - M)) ≤ ∫⁻ x, ENNReal.ofReal (g x) := by
  obtain ⟨ψ, smooth, pos, le, one, comp, norm⟩ := exists_radial
  apply le_of_tendsto (ENNReal.tendsto_ofReal (cutoff_limit mf pole far smooth comp one norm))
  filter_upwards [cutoff_good smooth comp pos le one hp] with t ht
  refine (test _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2).trans (lintegral_mono fun x => ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg x) (cutoff_le pos le p t x))

/-- The nonnegative mass assumption makes passage from extended to real
integrals lossless, including for zero total flux. -/
theorem integral_of_test_eq (hp : Function.Injective p) (mf : Measurable f)
    (pole : ∀ i, Tendsto (fun x => dist x (p i) * f x) (𝓝[≠] (p i)) (𝓝 (m i)))
    (far : Tendsto (fun x => dist x 0 * f x) (cocompact Space) (𝓝 M)) (mass : M ≤ ∑ i, m i)
    (meas : AEStronglyMeasurable g volume) (hg : ∀ x, 0 ≤ g x)
    (test : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → (∀ x ∈ tsupport φ, ∀ i, x ≠ p i) →
      (∫⁻ x, ENNReal.ofReal (φ x * g x)) = ENNReal.ofReal (∫ x, f x * (Δ φ) x)) :
    Integrable g ∧ ∫ x, g x = 4 * π * ((∑ i, m i) - M) := by
  have eq := le_antisymm
    (exhaust_le hp mf pole far meas (fun φ h k s o => (test φ h k s o).le))
    (le_exhaust hp mf pole far hg (fun φ h k s o => (test φ h k s o).ge))
  have pos : 0 ≤ᵐ[volume] g := Eventually.of_forall hg
  refine ⟨⟨meas, (hasFiniteIntegral_iff_ofReal pos).mpr
    (eq.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae pos meas, eq,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr mass))]

end
end Max.Hypotheses.PolyMax.Energy.Flux
