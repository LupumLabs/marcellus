import Max.Hypotheses.PolyMax.Energy.Flux.Exhaust
import Max.Hypotheses.PolyMax.Energy.Flux.Limits
import Max.Hypotheses.PolyMax.Energy.RootTest

/-! # Total square-root flux for signed charges

At each pole the residue is the square root of the absolute charge.
The exterior term uses the absolute value of the sum, even at zero
total charge. No dipole or equilibrium regularity assumption is needed.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology MeasureTheory Laplacian RootTest
open scoped Real ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

namespace RootTest

theorem measurable_root (p : Fin n → Space) (q : Fin n → ℝ) : Measurable (root p q) := by
  unfold root field weight
  fun_prop

theorem measurable_density (p : Fin n → Space) (q : Fin n → ℝ) :
    AEStronglyMeasurable (density p q) volume := by
  have ct : ContinuousOn (Δ (root p q)) {x | domain p q x} :=
    fun _ hx => (Ratio.laplacian_continuousAt (smooth_root hx)).continuousWithinAt
  have ms := (domain_open p q).measurableSet
  have eq : density p q = {x | domain p q x}.indicator (Δ (root p q)) := by
    ext x
    simp [density, Set.indicator]
  rw [eq]
  exact (aestronglyMeasurable_indicator_iff ms).mpr (ct.aestronglyMeasurable ms)

theorem pole_limit (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun x => dist x (p i) * root p q x) (𝓝[≠] (p i)) (𝓝 (√|q i|)) := by
  simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq dist_nonneg, root] using
    (Flux.pole_field hp q i).sqrt

theorem far_limit (p : Fin n → Space) (q : Fin n → ℝ) :
    Tendsto (fun x => dist x 0 * root p q x) (cocompact Space) (𝓝 (√|∑ i, q i|)) := by
  simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq dist_nonneg, root] using
    (Flux.far_field p q).sqrt

theorem mass (q : Fin n → ℝ) : √|∑ i, q i| ≤ ∑ i, √|q i| := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (Finset.abs_sum_le_sum_abs q _).trans ?_⟩
  simpa only [Real.sq_sqrt (abs_nonneg _)] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ => Real.sqrt_nonneg |q i|)

end RootTest

theorem root_flux_of_nontrivial (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) :
    Integrable (density p q) ∧
      (∫ x, density p q x) = 4 * π * ((∑ i, √|q i|) - √|∑ i, q i|) :=
  Flux.integral_of_test_eq hp (measurable_root p q) (pole_limit hp q) (far_limit p q)
    (mass q) (measurable_density p q) (density_nonneg p q) fun _ h c a o =>
      exact_test ⟨h, c, o⟩ a (dimH_equilibria hp hq)

variable [NeZero n]

theorem root_flux (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    Integrable (density p q) ∧
      (∫ x, density p q x) = 4 * π * ((∑ i, √|q i|) - √|∑ i, q i|) :=
  root_flux_of_nontrivial hp ⟨0, hq 0⟩

/-- The curvature defect is integrated off the sites and field zeros. -/
theorem integral_root_defect (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    (∫ x in {x | domain p q x}, Real.sqrt ‖field p q x‖ * defect p q x) =
      16 * π * ((∑ i, √|q i|) - √|∑ i, q i|) := by
  have eq : {x | domain p q x}.indicator
      (fun x => Real.sqrt ‖field p q x‖ * defect p q x) =
      fun x => 4 * density p q x := by
    ext x
    by_cases hx : domain p q x
    · rw [Set.indicator_of_mem (s := {x | domain p q x}) hx, density, if_pos hx,
        laplacian_root hx, root]
      ring
    simp [Set.indicator, hx, density]
  rw [← integral_indicator (domain_open p q).measurableSet, eq, integral_const_mul,
    (root_flux hp hq).2]
  ring

end
end Max.Hypotheses.PolyMax.Energy
