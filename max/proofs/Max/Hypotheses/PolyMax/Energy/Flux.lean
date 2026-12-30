import Max.Hypotheses.PolyMax.Energy.Exact
import Max.Hypotheses.PolyMax.Energy.Flux.Exhaust
import Max.Hypotheses.PolyMax.Energy.Flux.Limits

/-! # Global flux of the field-to-potential ratio

For distinct positive charges the integral is 4π(N−1) independently
of their spacing, strength ratios and the nature of their equilibria.
The density is extended by zero at poles and field zeros.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology MeasureTheory Laplacian
open scoped Real ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- The classical Laplacian of ‖F‖ / V on the regular domain. -/
def fluxDensity (p : Fin n → Space) (q : Fin n → ℝ) : Space → ℝ :=
  {x | domain p q x}.indicator (Δ (ratio p q))

theorem fluxDensity_zero (h : ¬ domain p q x) : fluxDensity p q x = 0 :=
  Set.indicator_of_notMem (s := {x | domain p q x}) h _

theorem measurable_ratio (p : Fin n → Space) (q : Fin n → ℝ) : Measurable (ratio p q) := by
  unfold ratio Kelvin.potential field weight
  fun_prop

variable [NeZero n]

theorem fluxDensity_eq (hq : ∀ i, 0 < q i) (hx : domain p q x) :
    fluxDensity p q x = ratio p q x *
      (defect p q x + ‖level p q x - (2 / Kelvin.potential p q x) • field p q x‖^2) / 2 :=
  (Set.indicator_of_mem (s := {x | domain p q x}) hx _).trans
    (laplacian_ratio hx.1 hx.2 (potential_pos hq hx.1).ne')

theorem fluxDensity_nonneg (hq : ∀ i, 0 < q i) (p : Fin n → Space) (x : Space) :
    0 ≤ fluxDensity p q x := by
  by_cases hx : domain p q x
  · rw [fluxDensity, Set.indicator_of_mem (s := {x | domain p q x}) hx]
    exact laplacian_ratio_nonneg hx.1 hx.2 (potential_pos hq hx.1)
  exact (fluxDensity_zero hx).ge

theorem fluxDensity_measurable (hq : ∀ i, 0 < q i) (p : Fin n → Space) :
    AEStronglyMeasurable (fluxDensity p q) volume := by
  have cont : ContinuousOn (Δ (ratio p q)) {x | domain p q x} := by
    intro x hx
    have V : ContDiffAt ℝ 2 (Kelvin.potential p q) x := by
      apply ContDiffAt.sum
      exact fun i _ => contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (hx.1 i))
        (dist_ne_zero.mpr (hx.1 i))
    have F : ContDiffAt ℝ 2 (field p q) x := (analyticAt_field hx.1 q).contDiffAt
    exact (Ratio.laplacian_continuousAt
      ((F.norm ℝ hx.2).div V (potential_pos hq hx.1).ne')).continuousWithinAt
  have measurable := (domain_open p q).measurableSet
  exact (aestronglyMeasurable_indicator_iff measurable).mpr (cont.aestronglyMeasurable measurable)

private theorem flux_test (hq : ∀ i, 0 < q i) (φ : Space → ℝ) :
    (fun x => φ x * fluxDensity p q x) = fun x =>
      if domain p q x then φ x * (ratio p q x *
        (defect p q x + ‖level p q x - (2 / Kelvin.potential p q x) • field p q x‖^2) / 2)
      else 0 := by
  funext x
  by_cases hx : domain p q x
  · rw [if_pos hx, fluxDensity_eq hq hx]
  rw [if_neg hx, fluxDensity_zero hx, mul_zero]

theorem fluxDensity_test (hq : ∀ i, 0 < q i) {φ : Space → ℝ} (smooth : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (nonneg : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (∫⁻ x, ENNReal.ofReal (φ x * fluxDensity p q x)) =
      ENNReal.ofReal (∫ x, ratio p q x * (Δ φ) x) := by
  simp_rw [congrFun (flux_test (p := p) hq φ)]
  exact ratio_test_eq hq smooth compact nonneg off

private theorem total_flux (hp : Function.Injective p) (hq : ∀ i, 0 < q i) :
    Integrable (fluxDensity p q) ∧ (∫ x, fluxDensity p q x) = 4 * π * (n - 1 : ℝ) := by
  have mass : (1:ℝ) ≤ ∑ _ : Fin n, (1:ℝ) := by
    simpa using (show (1:ℝ) ≤ n by exact_mod_cast (NeZero.one_le : 1 ≤ n))
  have h := Flux.integral_of_test_eq hp (measurable_ratio p q) (Flux.pole_limit hp hq)
    (Flux.far_limit hq) mass (fluxDensity_measurable hq p) (fluxDensity_nonneg hq p)
    (fun _ => fluxDensity_test hq)
  simpa using h

theorem integrable_fluxDensity (hp : Function.Injective p) (hq : ∀ i, 0 < q i) :
    Integrable (fluxDensity p q) :=
  (total_flux hp hq).1

/-- No transversality, separation scale or regularity of the zeros is required. -/
theorem integral_fluxDensity (hp : Function.Injective p) (hq : ∀ i, 0 < q i) :
    (∫ x, fluxDensity p q x) = 4 * π * (n - 1 : ℝ) :=
  (total_flux hp hq).2

end
end Max.Hypotheses.PolyMax.Energy
