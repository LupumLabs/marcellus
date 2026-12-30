import Max.Hypotheses.PolyMax.Energy.Scale.Ends
import Max.Hypotheses.PolyMax.Energy.Scale.Laplacian
import Max.Hypotheses.PolyMax.Energy.Flux.Exhaust

/-! # Total Laplacian of the reciprocal length -/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

open scoped ENNReal Classical

/-- The smooth source of `W` off the sites. -/
def density (p : Fin n → Space) (q : Fin n → ℝ) : Space → ℝ :=
  {x | ∀ i, x ≠ p i}.indicator (Δ (W p q))

theorem density_eq (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    density p q x = (Δ (W p q)) x :=
  Set.indicator_of_mem (s := {x | ∀ i, x ≠ p i}) away _

theorem measurable_W (p : Fin n → Space) (q : Fin n → ℝ) : Measurable (W p q) := by
  unfold W weight Kelvin.potential
  fun_prop

variable [NeZero n]

theorem density_nonneg (p : Fin n → Space) (pos : ∀ i, 0 < q i) (x : Space) :
    0 ≤ density p q x := by
  by_cases h : ∀ i, x ≠ p i
  · rw [density_eq q h]
    exact laplacian_W_nonneg pos h
  rw [density, Set.indicator_of_notMem (s := {x | ∀ i, x ≠ p i}) h]

theorem density_measurable (p : Fin n → Space) (pos : ∀ i, 0 < q i) :
    AEStronglyMeasurable (density p q) volume := by
  have cont : ContinuousOn (Δ (W p q)) {x | ∀ i, x ≠ p i} :=
    fun _ h => (Ratio.laplacian_continuousAt (W_smooth pos h)).continuousWithinAt
  have op : IsOpen {x | ∀ i, x ≠ p i} :=
    isOpen_iff_mem_nhds.mpr fun _ h => off_near h
  exact (aestronglyMeasurable_indicator_iff op.measurableSet).mpr
    (cont.aestronglyMeasurable op.measurableSet)

omit [NeZero n] in
private theorem test_eq (q : Fin n → ℝ) {φ : Space → ℝ}
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (fun x => φ x * density p q x) = fun x => φ x * (Δ (W p q)) x := by
  funext x
  by_cases hx : x ∈ tsupport φ
  · rw [density_eq q (off x hx)]
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem test (pos : ∀ i, 0 < q i) {φ : Space → ℝ}
    (h : ContDiff ℝ 2 φ) (comp : HasCompactSupport φ)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (∫ x, φ x * density p q x) = ∫ x, W p q x * (Δ φ) x := by
  rw [test_eq q off]
  exact Ratio.integral_test h comp (fun x hx => W_smooth pos (off x hx))

theorem W_total (hp : Function.Injective p) (pos : ∀ i, 0 < q i) :
    Integrable (density p q) ∧ (∫ x, density p q x) = 4 * π * (n - 1 : ℝ) := by
  have mass : (1:ℝ) ≤ ∑ _ : Fin n, (1:ℝ) := by
    simpa using (show (1:ℝ) ≤ n by exact_mod_cast (NeZero.one_le : 1 ≤ n))
  have h := Flux.integral_of_test_eq hp (measurable_W p q) (W_pole_limit hp pos)
    (W_far_limit p pos) mass (density_measurable p pos) (density_nonneg p pos)
  suffices Integrable (density p q) ∧
      (∫ x, density p q x) = 4 * π * ((∑ _ : Fin n, (1:ℝ)) - 1) by simpa using this
  apply h
  intro φ smooth comp nn off
  have i : Integrable (fun x => φ x * density p q x) := by
    rw [test_eq q off]
    exact Ratio.integrable_test_mul comp smooth.continuous fun x hx =>
      Ratio.laplacian_continuousAt (W_smooth pos (off x hx))
  rw [← test pos smooth comp off, ofReal_integral_eq_lintegral_ofReal i]
  exact Eventually.of_forall fun x => mul_nonneg (nn x) (density_nonneg p pos x)

theorem W_law (hp : Function.Injective p) (pos : ∀ i, 0 < q i) :
    Flux.Law p (fun _ => 1) 1 (W p q) (density p q) := by
  refine ⟨hp, measurable_W p q, fun _ a => (W_smooth pos a).continuousAt,
    W_pole_limit hp pos, W_far_limit p pos, (W_total hp pos).1, density_nonneg p pos, ?_⟩
  intro φ h comp _ off
  simpa only [mul_comm] using test pos h comp off

end
end Max.Hypotheses.PolyMax.Energy.Scale
