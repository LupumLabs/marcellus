import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Link

/-! # The strict guard of the landed class

Both classes below consist of absolutely continuous forward paths with integrable action in a
convex state set `D` of the unit square, with fixed ends, that meet the guard at the contact time:
`g(r(τ)) = θ`. The landed class asks for the strict prefix `g(r(t)) < θ` on `[t₀, τ)`; the weak
class keeps the contact and relaxes only the prefix, to `g(r(t)) ≤ θ` on `[t₀, τ]`. If the action
density is midpoint convex in state and rate jointly, the midpoint of a weak competitor and a landed
path stays in `D` by convexity, meets the guard at `τ` and is landed, so a landed minimizer is no
worse than the weak competitor: a landed minimizer is a weak minimizer. Displayed separable
densities `(a₀ + Σ αⱼ/(pⱼ + qⱼ x₁)) v₁² + (c₀ + Σ γₖ/(p'ₖ + q'ₖ x₂)) v₂²` are jointly convex,
termwise by `(v + w)²/(m + n) ≤ v²/m + w²/n`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord rate AC)

noncomputable section

/-- `(v + w)²/(m + n) ≤ v²/m + w²/n` for `m, n > 0`. -/
theorem sedrakyan {v w m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (v + w) ^ 2 / (m + n) ≤ v ^ 2 / m + w ^ 2 / n := by
  rw [div_add_div _ _ hm.ne' hn.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (v * n - w * m), mul_pos hm hn]

/-- A displayed coefficient is midpoint convex jointly with the squared rate. -/
theorem displayed_midpoint {J : Type*} [Fintype J] {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (α p q : J → ℝ)
    (hα : ∀ j, 0 ≤ α j) (hp : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, 0 < p j + q j * x) {x y v w : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (a₀ + ∑ j, α j / (p j + q j * ((x + y) / 2))) * ((v + w) / 2) ^ 2 ≤
      (a₀ + ∑ j, α j / (p j + q j * x)) * v ^ 2 / 2 +
        (a₀ + ∑ j, α j / (p j + q j * y)) * w ^ 2 / 2 := by
  have term (j : J) : α j / (p j + q j * ((x + y) / 2)) * ((v + w) / 2) ^ 2 ≤
      α j / (p j + q j * x) * v ^ 2 / 2 + α j / (p j + q j * y) * w ^ 2 / 2 := by
    have m := hp j x hx
    have n := hp j y hy
    have e : α j / (p j + q j * ((x + y) / 2)) * ((v + w) / 2) ^ 2 =
        α j * ((v + w) ^ 2 / ((p j + q j * x) + (p j + q j * y))) / 2 := by
      rw [show p j + q j * ((x + y) / 2) = ((p j + q j * x) + (p j + q j * y)) / 2 by ring]
      have : (p j + q j * x) + (p j + q j * y) ≠ 0 := by linarith
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left (sedrakyan (v := v) (w := w) m n) (hα j)
    have e' : α j / (p j + q j * x) * v ^ 2 / 2 + α j / (p j + q j * y) * w ^ 2 / 2 =
        α j * (v ^ 2 / (p j + q j * x) + w ^ 2 / (p j + q j * y)) / 2 := by ring
    rw [e']
    linarith
  have base : a₀ * ((v + w) / 2) ^ 2 ≤ a₀ * v ^ 2 / 2 + a₀ * w ^ 2 / 2 := by
    nlinarith [mul_nonneg ha₀ (sq_nonneg (v - w))]
  have sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => term j
  rw [Finset.sum_add_distrib] at sum
  have hL : (a₀ + ∑ j, α j / (p j + q j * ((x + y) / 2))) * ((v + w) / 2) ^ 2 =
      a₀ * ((v + w) / 2) ^ 2 + ∑ j, α j / (p j + q j * ((x + y) / 2)) * ((v + w) / 2) ^ 2 := by
    rw [add_mul, Finset.sum_mul]
  have hR₁ : (a₀ + ∑ j, α j / (p j + q j * x)) * v ^ 2 / 2 =
      a₀ * v ^ 2 / 2 + ∑ j, α j / (p j + q j * x) * v ^ 2 / 2 := by
    rw [add_mul, add_div, Finset.sum_mul, Finset.sum_div]
  have hR₂ : (a₀ + ∑ j, α j / (p j + q j * y)) * w ^ 2 / 2 =
      a₀ * w ^ 2 / 2 + ∑ j, α j / (p j + q j * y) * w ^ 2 / 2 := by
    rw [add_mul, add_div, Finset.sum_mul, Finset.sum_div]
  rw [hL, hR₁, hR₂]
  linarith

/-- The midpoint hypothesis of `landed_weak` for displayed coefficients
`a = a₀ + Σⱼ αⱼ/(pⱼ + qⱼ x)` and `c = c₀ + Σᵢ γᵢ/(p'ᵢ + q'ᵢ y)` with nonnegative numerators and
denominators positive on `[0, 1]`. -/
theorem displayed_mid {J K : Type*} [Fintype J] [Fintype K] {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hc₀ : 0 ≤ c₀) (α p q : J → ℝ) (hα : ∀ j, 0 ≤ α j)
    (hp : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, 0 < p j + q j * x) (γ p' q' : K → ℝ) (hγ : ∀ i, 0 ≤ γ i)
    (hp' : ∀ i, ∀ y ∈ Icc (0 : ℝ) 1, 0 < p' i + q' i * y) (x y v w : Coord)
    (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    (a₀ + ∑ j, α j / (p j + q j * ((x.1 + y.1) / 2))) * ((v.1 + w.1) / 2) ^ 2 +
        (c₀ + ∑ i, γ i / (p' i + q' i * ((x.2 + y.2) / 2))) * ((v.2 + w.2) / 2) ^ 2 ≤
      ((a₀ + ∑ j, α j / (p j + q j * x.1)) * v.1 ^ 2 +
          (c₀ + ∑ i, γ i / (p' i + q' i * x.2)) * v.2 ^ 2) / 2 +
        ((a₀ + ∑ j, α j / (p j + q j * y.1)) * w.1 ^ 2 +
          (c₀ + ∑ i, γ i / (p' i + q' i * y.2)) * w.2 ^ 2) / 2 := by
  have e₁ := displayed_midpoint ha₀ α p q hα hp (v := v.1) (w := w.1) hx.1 hy.1
  have e₂ := displayed_midpoint hc₀ γ p' q' hγ hp' (v := v.2) (w := w.2) hx.2 hy.2
  linarith

/-- Headline (strict guard). Let the action density `a(x₁) v₁² + c(x₂) v₂²`, with `a`, `c`
continuous and nonnegative on `[0, 1]`, be midpoint convex in state and rate on the unit square, let
`D` be a convex subset of the square, `g(x) = g₁ x₁ + g₂ x₂` and `t₀ ≤ t₁`. Let `r` be an
absolutely continuous forward path in `D` on `[t₀, t₁]` with integrable action, `g(r(τ)) = θ` and
`g(r(t)) < θ` for `t ∈ [t₀, τ)`, and let `r` cost no more than every competing path `ρ` of the same
kind: absolutely continuous, forward, in `D`, with integrable action, the ends of `r`,
`g(ρ(τ)) = θ` and `g(ρ(t)) < θ` for `t ∈ [t₀, τ)`. Then `r` costs no more than every absolutely
continuous forward path `r'` in `D` with integrable action, the ends of `r`, the contact
`g(r'(τ)) = θ` and the weak prefix `g(r'(t)) ≤ θ` for `t ∈ [t₀, τ]`. Both classes evaluate the
guard on the path's state and require the contact equality at `τ`. -/
theorem landed_weak {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1))
    (na : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a x) (nc : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ c x)
    (mid : ∀ x y v w : Coord, x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      a ((x.1 + y.1) / 2) * ((v.1 + w.1) / 2) ^ 2 + c ((x.2 + y.2) / 2) * ((v.2 + w.2) / 2) ^ 2 ≤
        (a x.1 * v.1 ^ 2 + c x.2 * v.2 ^ 2) / 2 + (a y.1 * w.1 ^ 2 + c y.2 * w.2 ^ 2) / 2)
    {D : Set Coord} (hDc : Convex ℝ D) (hD : D ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    {g₁ g₂ θ t₀ τ t₁ : ℝ} (ht : t₀ ≤ t₁) {r : ℝ → Coord}
    (hr : AC r t₀ t₁) (inD : ∀ t ∈ Icc t₀ t₁, r t ∈ D)
    (fwd : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : g₁ * (r τ).1 + g₂ * (r τ).2 = θ)
    (pre : ∀ t ∈ Ico t₀ τ, g₁ * (r t).1 + g₂ * (r t).2 < θ)
    (fin : IntegrableOn (fun t => a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2)
      (Ioc t₀ t₁))
    (min : ∀ r' : ℝ → Coord, AC r' t₀ t₁ → (∀ t ∈ Icc t₀ t₁, r' t ∈ D) →
      (∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2) →
      g₁ * (r' τ).1 + g₂ * (r' τ).2 = θ → (∀ t ∈ Ico t₀ τ, g₁ * (r' t).1 + g₂ * (r' t).2 < θ) →
      IntegrableOn (fun t => a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2)
        (Ioc t₀ t₁) → r' t₀ = r t₀ → r' t₁ = r t₁ →
      ∫ t in t₀..t₁, (a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2) ≤
        ∫ t in t₀..t₁, (a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2))
    (r' : ℝ → Coord) (hr' : AC r' t₀ t₁) (inD' : ∀ t ∈ Icc t₀ t₁, r' t ∈ D)
    (fwd' : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2)
    (hit' : g₁ * (r' τ).1 + g₂ * (r' τ).2 = θ)
    (weak : ∀ t ∈ Icc t₀ τ, g₁ * (r' t).1 + g₂ * (r' t).2 ≤ θ)
    (fin' : IntegrableOn (fun t => a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2)
      (Ioc t₀ t₁)) (e₀ : r' t₀ = r t₀) (e₁ : r' t₁ = r t₁) :
    ∫ t in t₀..t₁, (a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2) ≤
      ∫ t in t₀..t₁, (a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2) := by
  have hus : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le ht
  set m : ℝ → Coord := fun t => (((r' t).1 + (r t).1) / 2, ((r' t).2 + (r t).2) / 2) with hm
  have acm : AC m t₀ t₁ :=
    ⟨ac_congr (AbsolutelyContinuousOnInterval.const_mul (1 / 2) (hr'.first.fun_add hr.first))
        fun t _ => by simp only [m]; ring,
      ac_congr (AbsolutelyContinuousOnInterval.const_mul (1 / 2) (hr'.second.fun_add hr.second))
        fun t _ => by simp only [m]; ring⟩
  have diff (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f t₀ t₁) :
      ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), DifferentiableAt ℝ f t :=
    (ae_restrict_iff' measurableSet_Ioc).2 (hf.ae_differentiableAt.mono fun t h' hmem =>
      h' (by rw [hus]; exact Ioc_subset_Icc_self hmem))
  have dm : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), rate m t =
      (((rate r' t).1 + (rate r t).1) / 2, ((rate r' t).2 + (rate r t).2) / 2) := by
    filter_upwards [diff _ hr'.first, diff _ hr.first, diff _ hr'.second, diff _ hr.second]
      with t a₁ b₁ a₂ b₂
    simp only [rate, m]
    rw [((a₁.hasDerivAt.fun_add b₁.hasDerivAt).div_const 2).deriv,
      ((a₂.hasDerivAt.fun_add b₂.hasDerivAt).div_const 2).deriv]
  have memm (t : ℝ) (htI : t ∈ Icc t₀ t₁) : m t ∈ D := by
    have e : m t = (1 / 2 : ℝ) • r' t + (1 / 2 : ℝ) • r t := by
      refine Prod.ext ?_ ?_ <;> simp only [m, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
    rw [e]
    exact hDc (inD' t htI) (inD t htI) (by norm_num) (by norm_num) (by norm_num)
  set A : (ℝ → Coord) → ℝ → ℝ := fun s t =>
    a (s t).1 * (rate s t).1 ^ 2 + c (s t).2 * (rate s t).2 ^ 2 with hA
  have sq (t : ℝ) (htI : t ∈ Icc t₀ t₁) (s : ℝ → Coord) (hs : s t ∈ D) :
      s t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := hD hs
  have bound : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ A m t ∧ A m t ≤ A r' t / 2 + A r t / 2 := by
    filter_upwards [dm, ae_restrict_mem measurableSet_Ioc] with t ht' hmem
    have htI := Ioc_subset_Icc_self hmem
    have sm := sq t htI m (memm t htI)
    refine ⟨?_, ?_⟩
    · simp only [A]
      exact add_nonneg (mul_nonneg (na _ sm.1) (sq_nonneg _)) (mul_nonneg (nc _ sm.2) (sq_nonneg _))
    · have key := mid (r' t) (r t) (rate r' t) (rate r t) (sq t htI r' (inD' t htI))
        (sq t htI r (inD t htI))
      simp only [A, ht']
      exact key
  -- Measurability of the mixed action through the frozen coefficients.
  have meas : AEStronglyMeasurable (A m) (volume.restrict (Ioc t₀ t₁)) := by
    have cm := (acm.first.continuousOn).prodMk acm.second.continuousOn
    rw [hus] at cm
    have g₁ : ContinuousOn (fun t => StopCalibration.frozen a (m t).1) (Icc t₀ t₁) :=
      (StopCalibration.frozen_continuous ha).comp_continuousOn (continuous_fst.comp_continuousOn cm)
    have g₂ : ContinuousOn (fun t => StopCalibration.frozen c (m t).2) (Icc t₀ t₁) :=
      (StopCalibration.frozen_continuous hc).comp_continuousOn (continuous_snd.comp_continuousOn cm)
    have mg : AEStronglyMeasurable (fun t => StopCalibration.frozen a (m t).1 *
        (rate m t).1 ^ 2 + StopCalibration.frozen c (m t).2 * (rate m t).2 ^ 2)
        (volume.restrict (Ioc t₀ t₁)) := by
      refine ((g₁.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self).mul
        ((measurable_deriv _).pow_const 2).aestronglyMeasurable |>.add
        (((g₂.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self).mul
        ((measurable_deriv _).pow_const 2).aestronglyMeasurable)
    refine mg.congr ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t hmem => ?_))
    have sm := sq t (Ioc_subset_Icc_self hmem) m (memm t (Ioc_subset_Icc_self hmem))
    simp only [A, StopCalibration.frozen_eq sm.1, StopCalibration.frozen_eq sm.2]
  have dom : IntegrableOn (fun t => A r' t / 2 + A r t / 2) (Ioc t₀ t₁) :=
    (fin'.div_const 2).add (fin.div_const 2)
  have finm : IntegrableOn (A m) (Ioc t₀ t₁) :=
    dom.mono' meas (bound.mono fun t h => by
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have fwdm : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate m t).1 ∧ 0 ≤ (rate m t).2 := by
    filter_upwards [dm, fwd', fwd] with t h h' h''
    rw [h]
    exact ⟨by linarith [h'.1, h''.1], by linarith [h'.2, h''.2]⟩
  have key := min m acm memm fwdm (by simp only [m]; linarith) (fun t htI => by
      have := weak t ⟨htI.1, htI.2.le⟩
      have := pre t htI
      simp only [m]
      linarith) finm (by simp only [m, e₀]; ext <;> ring) (by simp only [m, e₁]; ext <;> ring)
  have le : ∫ t in t₀..t₁, A m t ≤ ∫ t in t₀..t₁, (A r' t / 2 + A r t / 2) := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact integral_mono_ae finm dom (bound.mono fun t h => h.2)
  have split : ∫ t in t₀..t₁, (A r' t / 2 + A r t / 2) =
      (∫ t in t₀..t₁, A r' t) / 2 + (∫ t in t₀..t₁, A r t) / 2 := by
    rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (fin'.div_const 2))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (fin.div_const 2)),
      intervalIntegral.integral_div, intervalIntegral.integral_div]
  change ∫ t in t₀..t₁, A r t ≤ ∫ t in t₀..t₁, A r' t
  change ∫ t in t₀..t₁, A r t ≤ ∫ t in t₀..t₁, A m t at key
  linarith

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.displayed_midpoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms displayed_midpoint

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.displayed_mid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms displayed_mid

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.landed_weak'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms landed_weak

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
