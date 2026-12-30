import Max.Hypotheses.PolyMax.Energy.Flux
import Max.Hypotheses.PolyMax.Energy.RootFlux
import Max.Hypotheses.PolyMax.Energy.Weighted

/-! # Pointwise reconstruction of the two physical fluxes

The comparison potential uses unit charges for the ratio and square
roots of the absolute charges for the signed field. The field is allowed
to vanish at the evaluation point.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory Filter Topology Laplacian
open scoped Real ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem test_real {g φ : Space → ℝ} {a : ℝ}
    (ig : Integrable g) (nn : ∀ x, 0 ≤ g x)
    (c : Continuous φ) (comp : HasCompactSupport φ) (pos : ∀ x, 0 ≤ φ x) (ha : 0 ≤ a)
    (eq : (∫⁻ x, ENNReal.ofReal (φ x * g x)) = ENNReal.ofReal a) :
    (∫ x, g x * φ x) = a := by
  have i : Integrable (fun x => g x * φ x) :=
    ig.locallyIntegrable.integrable_smul_right_of_hasCompactSupport c comp
  have hg : 0 ≤ᵐ[volume] fun x => g x * φ x :=
    Eventually.of_forall fun x => mul_nonneg (nn x) (pos x)
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg) ha).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal i hg]
  simpa only [mul_comm] using eq

theorem root_law (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) :
    Flux.Law p (fun i => √|q i|) (√|∑ i, q i|) (RootTest.root p q) (RootTest.density p q) := by
  refine ⟨hp, RootTest.measurable_root p q, fun _ h => RootTest.continuous_root h q,
    RootTest.pole_limit hp q, RootTest.far_limit p q, (root_flux_of_nontrivial hp hq).1,
    RootTest.density_nonneg p q, fun _ h c a o => ?_⟩
  exact test_real (root_flux_of_nontrivial hp hq).1 (RootTest.density_nonneg p q)
    h.continuous c a (RootTest.test_nonneg q h c a o)
    (RootTest.exact_test ⟨h, c, o⟩ a (dimH_equilibria hp hq))

theorem root_representation (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) :
    Integrable (fun y => RootTest.density p q y / dist x y) ∧
    (∫ y, RootTest.density p q y / dist x y) =
      4 * π * ((∑ i, √|q i| / dist x (p i)) - √‖field p q x‖) :=
  (root_law hp hq).representation away

variable [NeZero n]

theorem ratio_law (hp : Function.Injective p) (hq : ∀ i, 0 < q i) :
    Flux.Law p (fun _ => 1) 1 (ratio p q) (fluxDensity p q) := by
  refine ⟨hp, measurable_ratio p q, fun _ h => ratio_continuousAt h (potential_pos hq h).ne',
    Flux.pole_limit hp hq, Flux.far_limit hq, integrable_fluxDensity hp hq, fluxDensity_nonneg hq p,
    fun _ h c a o => ?_⟩
  exact test_real (integrable_fluxDensity hp hq) (fluxDensity_nonneg hq p)
    h.continuous c a (ratio_integral_nonneg hq h c a o) (fluxDensity_test hq h c a o)

theorem ratio_representation (hp : Function.Injective p) (hq : ∀ i, 0 < q i)
    (away : ∀ i, x ≠ p i) :
    Integrable (fun y => fluxDensity p q y / dist x y) ∧
    (∫ y, fluxDensity p q y / dist x y) =
      4 * π * ((∑ i, 1 / dist x (p i)) - ratio p q x) :=
  (ratio_law hp hq).representation away

end
end Max.Hypotheses.PolyMax.Energy
