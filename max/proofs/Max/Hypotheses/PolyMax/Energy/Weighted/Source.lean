import Max.Hypotheses.PolyMax.Energy.Weighted.Limit

/-! # One-sided sources need no prior integrability bound

For a nonnegative source identified off the poles, Fatou's lemma gives
integrability from the truncated balance itself.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian
open scoped Real ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {M b a : ℝ} {f g φ ψ u : Space → ℝ}

private theorem recover (hp : Function.Injective p)
    (smooth : ContDiff ℝ 2 ψ) (comp : HasCompactSupport ψ) (pos : ∀ x, 0 ≤ ψ x)
    (le : ∀ x, ψ x ≤ 1) (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (cont : ∀ x, (∀ i, x ≠ p i) → ContinuousAt u x)
    (nn : ∀ x, (∀ i, x ≠ p i) → 0 ≤ u x)
    (lim : Tendsto (fun t => ∫ x, u x * cutoff ψ p t x) (𝓝[>] 0) (𝓝 a)) :
    Integrable u ∧ (∫ x, u x) = a := by
  have away : ∀ᵐ x : Space, ∀ i, x ≠ p i := ae_all_iff.mpr fun i => volume.ae_ne (p i)
  have mu : Measurable u := by
    apply measurable_of_measurable_on_compl_finite _ (Set.finite_range p)
    apply Continuous.measurable
    apply ContinuousOn.restrict
    exact fun x hx => (cont x fun i e => hx ⟨i, e.symm⟩).continuousWithinAt
  let F (t : ℝ) (x : Space) := ENNReal.ofReal (u x * cutoff ψ p t x)
  have hm (t) : AEMeasurable (F t) volume :=
    (mu.mul (cutoff_smooth smooth p t).continuous.measurable).aemeasurable.ennreal_ofReal
  have iu : Integrable u := by
    refine ⟨mu.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (away.mono nn)).mpr ?_⟩
    have lower := lintegral_liminf_le' (u := 𝓝[>] (0:ℝ)) hm
    have conv := ENNReal.tendsto_ofReal lim
    refine lt_of_le_of_lt (b := ENNReal.ofReal a) ?_ ENNReal.ofReal_lt_top
    refine le_trans ?_ (lower.trans ((liminf_le_liminf ?_).trans_eq conv.liminf_eq))
    · apply lintegral_mono_ae
      filter_upwards [away] with x hx
      have c : Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (u x))) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [cutoff_one comp one p x hx] with t ht
        simp [F, ht]
      exact c.liminf_eq.ge
    filter_upwards [cutoff_good smooth comp pos le one hp] with t ht
    have i : Integrable (fun x => u x * cutoff ψ p t x) := by
      simpa only [mul_comm] using Ratio.integrable_test_mul (f := u) ht.2.1 ht.1.continuous
        (fun x hx => cont x (ht.2.2.2 x hx))
    exact (ofReal_integral_eq_lintegral_ofReal i
      (away.mono fun x hx => mul_nonneg (nn _ hx) (ht.2.2.1 _))).ge
  exact ⟨iu, tendsto_nhds_unique (cutoff_integral_limit hp iu smooth comp pos le one) lim⟩

/-- Total mass of a nonnegative source `-f Δφ` specified away from the sites. -/
theorem Law.source (h : Law p m M f g) (w : Weight p φ b)
    (nn : ∀ x, (∀ i, x ≠ p i) → 0 ≤ u x)
    (eq : ∀ x, (∀ i, x ≠ p i) → u x = -(f x * (Δ φ) x)) :
    Integrable u ∧ (∫ x, u x) = 4 * π * ((∑ i, m i * φ (p i)) - M * b) -
      ∫ x, g x * φ x := by
  obtain ⟨ψ, smooth, pos, le, one, comp, norm⟩ := exists_radial
  refine recover h.distinct smooth comp pos le one ?_ nn ?_
  · intro x hx
    apply ((h.continuous x hx).mul (g := Δ φ)
      (Ratio.laplacian_continuousAt (w.smooth x hx))).neg.congr_of_eventuallyEq
    filter_upwards [eventually_all.mpr (fun i => eventually_ne_nhds (hx i))] with y hy
    exact eq y hy
  have lim := (h.truncate_limit w smooth comp pos le one norm).neg
  rw [neg_sub] at lim
  apply lim.congr
  intro t
  rw [← integral_neg]
  apply integral_congr_ae
  have away : ∀ᵐ x : Space, ∀ i, x ≠ p i := ae_all_iff.mpr fun i => volume.ae_ne (p i)
  filter_upwards [away] with x hx
  rw [eq x hx, neg_mul]

end
end Max.Hypotheses.PolyMax.Energy.Flux
