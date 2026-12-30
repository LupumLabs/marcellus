import Max.Hypotheses.PolyMax.Energy.Ratio.Test
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Tests with prescribed limits at the sites and infinity

In dimension three, inverse-distance residues give local integrability.
The weight may have a cusp at a site. Only its scaled first derivatives
need to vanish there.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian Metric

set_option autoImplicit false
noncomputable section

/-- A nonnegative volume density, with no singular sources except
the listed inverse-distance poles. -/
structure Law {n : ℕ} (p : Fin n → Space) (m : Fin n → ℝ) (M : ℝ)
    (f g : Space → ℝ) : Prop where
  distinct : Function.Injective p
  measurable : Measurable f
  continuous : ∀ x, (∀ i, x ≠ p i) → ContinuousAt f x
  pole : ∀ i, Tendsto (fun x => dist x (p i) * f x) (𝓝[≠] (p i)) (𝓝 (m i))
  far : Tendsto (fun x => dist x 0 * f x) (cocompact Space) (𝓝 M)
  integrable : Integrable g
  nonneg : ∀ x, 0 ≤ g x
  test : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x) → (∀ x ∈ tsupport φ, ∀ i, x ≠ p i) →
    (∫ x, g x * φ x) = ∫ x, f x * (Δ φ) x

/-- A bounded weight with limit `b` at infinity. Integrability of the
weighted Laplacian is a separate condition. -/
structure Weight {n : ℕ} (p : Fin n → Space) (φ : Space → ℝ) (b : ℝ) : Prop where
  continuous : Continuous φ
  nonneg : ∀ x, 0 ≤ φ x
  smooth : ∀ x, (∀ i, x ≠ p i) → ContDiffAt ℝ 2 φ x
  far : Tendsto φ (cocompact Space) (𝓝 b)
  deriv_far : Tendsto (fun x => ‖x‖ * ‖fderiv ℝ φ x‖) (cocompact Space) (𝓝 0)
  deriv_pole : ∀ i, Tendsto (fun x => dist x (p i) * ‖fderiv ℝ φ x‖)
    (𝓝[≠] (p i)) (𝓝 0)

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {M b : ℝ} {f g φ : Space → ℝ}

theorem Law.decay (h : Law p m M f g) : Tendsto f (cocompact Space) (𝓝 0) := by
  apply (h.far.div_atTop tendsto_norm_cocompact_atTop).congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  rw [dist_zero_right, mul_div_cancel_left₀ _ hx.ne']

theorem Law.locallyIntegrable (h : Law p m M f g) : LocallyIntegrable f := by
  intro c
  obtain ⟨a, lim⟩ : ∃ a, Tendsto (fun y => dist y c * f y) (𝓝[≠] c) (𝓝 a) := by
    by_cases hc : ∃ i, c = p i
    · obtain ⟨i, rfl⟩ := hc
      exact ⟨_, h.pole i⟩
    exact ⟨_, ((continuousAt_id.dist (continuousAt_const (y := c))).mul
      (h.continuous c (not_exists.mp hc))).mono_left nhdsWithin_le_nhds⟩
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (lim.norm.eventually (gt_mem_nhds (show ‖a‖ < ‖a‖ + 1 by linarith))))
  refine ⟨ball c r, ball_mem_nhds c hr, ?_⟩
  have i : IntegrableOn (fun y => f (y + c)) (ball (0:Space) r) := by
    apply integrableOn_ball_of_norm_le_rpow (C := ‖a‖ + 1) (α := 1)
      (by simp [Space]) (by simp [Space]) _ (h.measurable.comp (by fun_prop)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne 0)]
      with y hy nz
    have neq : y + c ≠ c := by simpa
    have mem : y + c ∈ ball c r := by simpa [mem_ball, dist_eq_norm] using hy
    have lt := sub mem neq
    change ‖dist (y + c) c * f (y + c)‖ < ‖a‖ + 1 at lt
    rw [norm_mul, Real.norm_of_nonneg dist_nonneg, dist_eq_norm, add_sub_cancel_right] at lt
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr nz), mul_comm]
    exact lt.le
  rw [← integrable_indicator_iff measurableSet_ball] at i ⊢
  refine (i.comp_sub_right c).congr (Eventually.of_forall fun y => ?_)
  simp [Set.indicator, mem_ball, dist_eq_norm]

theorem Weight.integrable (w : Weight p φ b) (ig : Integrable g) :
    Integrable (fun x => g x * φ x) := by
  obtain ⟨K, ck, out⟩ := mem_cocompact.mp
    (w.far.norm.eventually (gt_mem_nhds (show ‖b‖ < ‖b‖ + 1 by linarith)))
  obtain ⟨C, bound⟩ := ck.exists_bound_of_continuousOn w.continuous.continuousOn
  apply ig.mul_bdd (c := max C (‖b‖ + 1)) w.continuous.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ K
  · exact (bound x hx).trans (le_max_left _ _)
  exact (show ‖φ x‖ < ‖b‖ + 1 from out hx).le.trans (le_max_right _ _)

theorem weight_of_smooth (p : Fin n → Space) (h : ContDiff ℝ 2 φ) (pos : ∀ x, 0 ≤ φ x)
    (far : Tendsto φ (cocompact Space) (𝓝 b))
    (decay : Tendsto (fun x => ‖x‖ * ‖fderiv ℝ φ x‖) (cocompact Space) (𝓝 0)) :
    Weight p φ b := by
  refine ⟨h.continuous, pos, fun _ _ => h.contDiffAt, far, decay, fun i => ?_⟩
  have t := ((continuous_id.dist (continuous_const (y := p i))).mul
    (h.continuous_fderiv (by norm_num)).norm).continuousAt (x := p i)
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa only [Pi.mul_def, id_eq, dist_self, zero_mul] using t.tendsto

end
end Max.Hypotheses.PolyMax.Energy.Flux
