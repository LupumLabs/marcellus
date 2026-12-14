import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap.Reference

/-!
Integrated stability and the fixed cubic obstruction. On each slab the support remainder of
`F` at the slab clock, integrated against an absolutely continuous competitor with the same
end values, gives `A(q) - A* ≥ ∫ (q' - s*')²`: the Euler term is an exact derivative that
vanishes at both slab ends. The diagonal average reduces every two-coordinate competitor to
this scalar comparison without raising its action or its cubic panel count.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap

noncomputable section

variable {P : ℕ}

/-- A continuous within-derivative on `[a, b]` makes a function absolutely continuous. -/
theorem absolutelyContinuous_of_hasDerivWithinAt {u u' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hc : ContinuousOn u' (Icc a b)) : AbsolutelyContinuousOnInterval u a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : LipschitzOnWith (Real.toNNReal C) u (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
      exact (hC t ht).trans (le_max_left _ _)
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

namespace SlabClock

variable {a b sa sb : ℝ} (S : SlabClock a b sa sb)

/-- Momentum `F_v(s*, s*') = 2 g(s*) s*'`. -/
def momentum (t : ℝ) : ℝ := 2 * metric (S.clock t) * S.velocity t

/-- Euler equation along the slab clock: `d/dt F_v(s*, s*') = F_s(s*, s*')`. -/
theorem hasDerivWithinAt_momentum {t : ℝ} (ht : t ∈ Icc a b) (hs : -1 < S.clock t) :
    HasDerivWithinAt S.momentum (-(S.velocity t ^ 2 / (1 + S.clock t) ^ 2)) (Icc a b) t := by
  have d := S.hasDeriv t ht
  have h₁ : 1 + S.clock t ≠ 0 := by linarith
  have h₂ : 2 + S.clock t ≠ 0 := by linarith
  have h₂' : S.clock t + 2 ≠ 0 := by linarith
  have hv2 : S.velocity t ^ 2 = S.speed ^ 2 * ((1 + S.clock t) / (2 + S.clock t)) := by
    rw [velocity, mul_pow, profile_sq hs]
  have hg := (((hasDerivWithinAt_const t _ (1 : ℝ)).fun_div (d.const_add 1) h₁).const_add
    1).const_mul 2
  refine (hg.fun_mul (S.hasDerivWithinAt_velocity ht hs)).congr_deriv ?_
  change 2 * ((0 * (1 + S.clock t) - 1 * S.velocity t) / (1 + S.clock t) ^ 2) * S.velocity t +
    2 * (1 + 1 / (1 + S.clock t)) * (S.speed ^ 2 / (2 * (S.clock t + 2) ^ 2)) = _
  rw [show 2 * ((0 * (1 + S.clock t) - 1 * S.velocity t) / (1 + S.clock t) ^ 2) *
      S.velocity t = -2 * S.velocity t ^ 2 / (1 + S.clock t) ^ 2 by ring, hv2]
  field_simp
  ring

/-- Integrated stability on an increasing slab above `-1`:
`∫ (q' - s*')² ≤ ∫ F(q, q') - c² (b - a)` for every absolutely continuous `q` above `-1`
with the slab's end values and finite action. The misfit is integrable. -/
theorem stability (hab : a < b) (hsa : -1 < sa) (hs : sa < sb) {q : ℝ → ℝ}
    (hq : AbsolutelyContinuousOnInterval q a b) (hqa : q a = sa) (hqb : q b = sb)
    (above : ∀ t ∈ Icc a b, -1 < q t)
    (finite : IntervalIntegrable (fun t => lagrangian (q t) (deriv q t)) volume a b) :
    IntervalIntegrable (fun t => (deriv q t - S.velocity t) ^ 2) volume a b ∧
      (∫ t in a..b, (deriv q t - S.velocity t) ^ 2) ≤
        (∫ t in a..b, lagrangian (q t) (deriv q t)) - S.speed ^ 2 * (b - a) := by
  obtain ⟨-, hmem⟩ := S.speed_pos_and_mem hab hs
  have sAbove (t : ℝ) (ht : t ∈ Icc a b) : -1 < S.clock t := by linarith [(hmem t ht).1]
  have vCont : ContinuousOn S.velocity (Icc a b) := fun t ht =>
    (S.hasDerivWithinAt_velocity ht (sAbove t ht)).continuousWithinAt
  have sAC : AbsolutelyContinuousOnInterval S.clock a b :=
    absolutelyContinuous_of_hasDerivWithinAt hab.le S.hasDeriv vCont
  have pCont : ContinuousOn (fun t => -(S.velocity t ^ 2 / (1 + S.clock t) ^ 2)) (Icc a b) :=
    ((vCont.pow 2).div ((continuousOn_const.add S.continuousOn).pow 2) fun t ht => by
      have : 0 < 1 + S.clock t := by linarith [sAbove t ht]
      positivity).neg
  have pAC : AbsolutelyContinuousOnInterval S.momentum a b :=
    absolutelyContinuous_of_hasDerivWithinAt hab.le
      (fun t ht => S.hasDerivWithinAt_momentum ht (sAbove t ht)) pCont
  have ΦAC : AbsolutelyContinuousOnInterval (fun t => S.momentum t * (q t - S.clock t)) a b :=
    pAC.fun_mul (hq.fun_sub sAC)
  have hzero : (∫ t in a..b, deriv (fun t => S.momentum t * (q t - S.clock t)) t) = 0 := by
    rw [ΦAC.integral_deriv_eq_sub, hqa, hqb, S.start, S.stop]
    ring
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun t => S.momentum t * (q t - S.clock t)) t ≤
        lagrangian (q t) (deriv q t) - S.speed ^ 2 - (deriv q t - S.velocity t) ^ 2 := by
    apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hq.ae_differentiableAt]
      with t ht hdiff
    have htI := Ioo_subset_Icc_self ht
    have hdq := (hdiff (by rw [uIcc_of_le hab.le]; exact htI)).hasDerivAt
    have hdp := (S.hasDerivWithinAt_momentum htI (sAbove t htI)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [(hdp.fun_mul (hdq.fun_sub (S.hasDerivAt ht))).deriv]
    have hsup := lagrangian_support (above t htI) (sAbove t htI) (deriv q t) (S.velocity t)
    rw [S.lagrangian_eq (sAbove t htI)] at hsup
    unfold momentum
    linarith
  have misfit : IntervalIntegrable (fun t => (deriv q t - S.velocity t) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hL := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp finite
    have hv : IntegrableOn (fun t => S.velocity t ^ 2) (Ioc a b) :=
      ((vCont.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine Integrable.mono' ((hL.const_mul 2).add (hv.const_mul 2))
      (((measurable_deriv q).aestronglyMeasurable.sub
        ((vCont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h₁ := mul_le_mul_of_nonneg_right (one_le_metric (above t (Ioc_subset_Icc_self ht)))
      (sq_nonneg (deriv q t))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change _ ≤ 2 * lagrangian (q t) (deriv q t) + 2 * S.velocity t ^ 2
    unfold lagrangian
    nlinarith [sq_nonneg (deriv q t + S.velocity t)]
  refine ⟨misfit, ?_⟩
  have hmono := intervalIntegral.integral_mono_ae_restrict hab.le ΦAC.intervalIntegrable_deriv
    ((finite.sub intervalIntegrable_const).sub misfit) hderiv
  rw [hzero, intervalIntegral.integral_sub (finite.sub intervalIntegrable_const) misfit,
    intervalIntegral.integral_sub finite intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- The metric speed is the metric length over the slab duration:
`c (b - a) = ∫_{sa}^{sb} √g`. With duration `1/2` this is `c = 2 I`. -/
theorem speed_mul_length (hab : a < b) (hsa : -1 < sa) (hs : sa < sb) :
    S.speed * (b - a) = ∫ σ in sa..sb, √(metric σ) := by
  obtain ⟨-, hmem⟩ := S.speed_pos_and_mem hab hs
  have sAbove (t : ℝ) (ht : t ∈ Icc a b) : -1 < S.clock t := by linarith [(hmem t ht).1]
  have hI : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hO : Ioo (min a b) (max a b) = Ioo a b := by rw [min_eq_left hab.le, max_eq_right hab.le]
  have vCont : ContinuousOn S.velocity (Icc a b) := fun t ht =>
    (S.hasDerivWithinAt_velocity ht (sAbove t ht)).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (f := S.clock) (f' := S.velocity)
    (g := fun σ => √(metric σ)) (hI ▸ S.continuousOn)
    (hO ▸ fun t ht => (S.hasDerivAt ht).hasDerivWithinAt) (hI ▸ vCont) (by
      rw [hI]
      rintro _ ⟨t, ht, rfl⟩
      have h : 0 < 1 + S.clock t := by linarith [sAbove t ht]
      refine (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt ?_)
      exact (continuousAt_const.add (continuousAt_const.div (continuousAt_const.add
        continuousAt_id) h.ne')).continuousWithinAt)
  rw [S.start, S.stop] at hsub
  rw [← hsub, intervalIntegral.integral_congr (g := fun _ => S.speed) fun t ht => ?_,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hI] at ht
  have h := sAbove t ht
  have hm : 0 ≤ metric (S.clock t) := zero_le_one.trans (one_le_metric h)
  have hprod : metric (S.clock t) * ((1 + S.clock t) / (2 + S.clock t)) = 1 := by
    rw [← profile_sq h]
    exact metric_mul_profile_sq h
  have hp : √(metric (S.clock t)) * profile (S.clock t) = 1 := by
    rw [profile, ← Real.sqrt_mul hm, hprod, Real.sqrt_one]
  change √(metric (S.clock t)) * (S.speed * profile (S.clock t)) = S.speed
  linear_combination S.speed * hp

end SlabClock

/-- **L6**, integrated. The diagonal average `w = (x₁ + x₂)/2` of a pair above `-1` is
absolutely continuous, and its scalar action is at most the pair's action
`∫ (F(x₁, x₁') + F(x₂, x₂'))/2 = ∫ x'ᵀ G(x) x'`. -/
theorem diagonal_action_le {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h₁ : AbsolutelyContinuousOnInterval x₁ a b) (h₂ : AbsolutelyContinuousOnInterval x₂ a b)
    (above : ∀ t ∈ Icc a b, -1 < x₁ t ∧ -1 < x₂ t)
    (finite : IntervalIntegrable
      (fun t => (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) volume a b) :
    AbsolutelyContinuousOnInterval (fun t => (x₁ t + x₂ t) / 2) a b ∧
      IntervalIntegrable (fun t => lagrangian ((x₁ t + x₂ t) / 2)
        (deriv (fun t => (x₁ t + x₂ t) / 2) t)) volume a b ∧
      (∫ t in a..b, lagrangian ((x₁ t + x₂ t) / 2) (deriv (fun t => (x₁ t + x₂ t) / 2) t)) ≤
        ∫ t in a..b, (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2 := by
  set w : ℝ → ℝ := fun t => (x₁ t + x₂ t) / 2 with hw
  have wAC : AbsolutelyContinuousOnInterval w a b := by
    have e : w = fun t => (1 / 2 : ℝ) * (x₁ t + x₂ t) := funext fun t => by rw [hw]; ring
    rw [e]
    exact (h₁.fun_add h₂).const_mul _
  have wAbove (t : ℝ) (ht : t ∈ Icc a b) : -1 < w t := by
    rw [hw]
    linarith [(above t ht).1, (above t ht).2]
  have pointwise : ∀ᵐ t ∂volume.restrict (Icc a b),
      lagrangian (w t) (deriv w t) ≤
        (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h₁.ae_differentiableAt,
      ae_restrict_of_ae h₂.ae_differentiableAt] with t ht d₁ d₂
    have hu : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ht
    rw [(((d₁ hu).hasDerivAt.fun_add (d₂ hu).hasDerivAt).div_const 2).deriv]
    exact lagrangian_average_le (above t ht).1 (above t ht).2 _ _
  have wFin : IntervalIntegrable (fun t => lagrangian (w t) (deriv w t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hF := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp finite
    have gCont : ContinuousOn (fun t => metric (w t)) (Ioc a b) := by
      refine continuousOn_const.add (continuousOn_const.div (continuousOn_const.add
        (wAC.continuousOn.mono ?_)) fun t ht => ?_)
      · rw [uIcc_of_le hab]
        exact Ioc_subset_Icc_self
      · linarith [wAbove t (Ioc_subset_Icc_self ht)]
    refine Integrable.mono' hF ((gCont.aestronglyMeasurable measurableSet_Ioc).mul
      ((measurable_deriv w).aestronglyMeasurable.pow 2)) ?_
    have hle := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self pointwise
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioc] with t h ht
    rw [Real.norm_eq_abs, abs_of_nonneg (lagrangian_nonneg (wAbove t (Ioc_subset_Icc_self ht)) _)]
    exact h
  exact ⟨wAC, wFin, intervalIntegral.integral_mono_ae_restrict hab wFin finite pointwise⟩

/-- Integrated stability for every two-coordinate competitor in the fixed algebraic model
`T = 1`, `τ = 1/2`, `D = {0 ≤ x₂ ≤ x₁ ≤ 1}`, observation `x₁ + x₂ = 1` at `τ`,
`G(x) = diag(g(x₁), g(x₂))/2`. An absolutely continuous competitor with finite action from the
corner `0` to `(1, 1)` that meets the observation line at `τ`, at any point, exceeds the
reference action `A* = (c₁² + c₂²)/2` by at least the first-slab squared velocity error of
its diagonal average. Only nonnegativity is used from `D`. -/
theorem diagonal_stability (S₁ : SlabClock 0 (1 / 2) 0 (1 / 2))
    (S₂ : SlabClock (1 / 2) 1 (1 / 2) 1) {x₁ x₂ : ℝ → ℝ}
    (h₁ : AbsolutelyContinuousOnInterval x₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (domain : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t ∧ 0 ≤ x₂ t)
    (start : x₁ 0 = 0 ∧ x₂ 0 = 0) (contact : x₁ (1 / 2) + x₂ (1 / 2) = 1)
    (stop : x₁ 1 = 1 ∧ x₂ 1 = 1)
    (finite : IntervalIntegrable
      (fun t => (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) volume 0 1) :
    (S₁.speed ^ 2 + S₂.speed ^ 2) / 2 +
        (∫ t in (0 : ℝ)..1 / 2, (deriv (fun t => (x₁ t + x₂ t) / 2) t - S₁.velocity t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2 := by
  have above (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : -1 < x₁ t ∧ -1 < x₂ t :=
    ⟨by linarith [(domain t ht).1], by linarith [(domain t ht).2]⟩
  obtain ⟨wAC, wFin, wLe⟩ := diagonal_action_le zero_le_one h₁ h₂ above finite
  have sub₁ : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have sub₂ : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have wAbove (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : -1 < (x₁ t + x₂ t) / 2 := by
    linarith [(above t ht).1, (above t ht).2]
  have st₁ := S₁.stability (by norm_num) (by norm_num) (by norm_num) (wAC.mono sub₁)
    (by linarith [start.1, start.2]) (by linarith [contact])
    (fun t ht => wAbove t (Icc_subset_Icc le_rfl (by norm_num) ht)) (wFin.mono_set sub₁)
  have st₂ := S₂.stability (by norm_num) (by norm_num) (by norm_num) (wAC.mono sub₂)
    (by linarith [contact]) (by linarith [stop.1, stop.2])
    (fun t ht => wAbove t (Icc_subset_Icc (by norm_num) le_rfl ht)) (wFin.mono_set sub₂)
  have nonneg₂ : 0 ≤ ∫ t in (1 / 2 : ℝ)..1,
      (deriv (fun t => (x₁ t + x₂ t) / 2) t - S₂.velocity t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have split := intervalIntegral.integral_add_adjacent_intervals (wFin.mono_set sub₁)
    (wFin.mono_set sub₂)
  linarith [st₁.2, st₂.2]

/-- **Theorem 5**, given the two slab optima. Every competitor of `diagonal_stability` whose
coordinates are cubic on the same `P` panels with arbitrary real seams pays
`1 / (2551500000 P⁶)` above `A* = (c₁² + c₂²)/2`. -/
theorem cubic_obstruction (S₁ : SlabClock 0 (1 / 2) 0 (1 / 2))
    (S₂ : SlabClock (1 / 2) 1 (1 / 2) 1) {x₁ x₂ : ℝ → ℝ}
    (h₁ : AbsolutelyContinuousOnInterval x₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (domain : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t ∧ 0 ≤ x₂ t)
    (start : x₁ 0 = 0 ∧ x₂ 0 = 0) (contact : x₁ (1 / 2) + x₂ (1 / 2) = 1)
    (stop : x₁ 1 = 1 ∧ x₂ 1 = 1)
    (finite : IntervalIntegrable
      (fun t => (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) volume 0 1)
    (s : Seams P) (hcover : 1 / 2 ≤ s.knot P) (cubic₁ : CubicOn s x₁) (cubic₂ : CubicOn s x₂) :
    (S₁.speed ^ 2 + S₂.speed ^ 2) / 2 + 1 / (2551500000 * (P : ℝ) ^ 6) ≤
      ∫ t in (0 : ℝ)..1,
        (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2 := by
  have stable := diagonal_stability S₁ S₂ h₁ h₂ domain start contact stop finite
  have gap := (piecewise_quadratic_misfit S₁.firstBend (by norm_num) (by norm_num) s hcover
    (cubic₁.average cubic₂).deriv).2
  have e : (16 / 225 : ℝ) ^ 2 * (1 / 2) ^ 7 / (100800 * (P : ℝ) ^ 6) =
      1 / (2551500000 * (P : ℝ) ^ 6) := by ring
  linarith

/-- The reference action is `A* = (c₁² + c₂²)/2 = 2 (I₁² + I₂²)` with the metric lengths
`I₁ = ∫₀^{1/2} √g` and `I₂ = ∫_{1/2}^1 √g`. -/
theorem reference_action_eq (S₁ : SlabClock 0 (1 / 2) 0 (1 / 2))
    (S₂ : SlabClock (1 / 2) 1 (1 / 2) 1) :
    (S₁.speed ^ 2 + S₂.speed ^ 2) / 2 =
      2 * ((∫ σ in (0 : ℝ)..1 / 2, √(metric σ)) ^ 2 +
        (∫ σ in (1 / 2 : ℝ)..1, √(metric σ)) ^ 2) := by
  rw [← S₁.speed_mul_length (by norm_num) (by norm_num) (by norm_num),
    ← S₂.speed_mul_length (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- **Theorem 5**, budget form. A cubic certificate within a budget `H` that is less than
`3 · 2^-Q` above `A*` needs `2^Q < 7654500000 P⁶` panels. -/
theorem cubic_panel_count (S₁ : SlabClock 0 (1 / 2) 0 (1 / 2))
    (S₂ : SlabClock (1 / 2) 1 (1 / 2) 1) {x₁ x₂ : ℝ → ℝ}
    (h₁ : AbsolutelyContinuousOnInterval x₁ 0 1) (h₂ : AbsolutelyContinuousOnInterval x₂ 0 1)
    (domain : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t ∧ 0 ≤ x₂ t)
    (start : x₁ 0 = 0 ∧ x₂ 0 = 0) (contact : x₁ (1 / 2) + x₂ (1 / 2) = 1)
    (stop : x₁ 1 = 1 ∧ x₂ 1 = 1)
    (finite : IntervalIntegrable
      (fun t => (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) volume 0 1)
    (s : Seams P) (hcover : 1 / 2 ≤ s.knot P) (cubic₁ : CubicOn s x₁) (cubic₂ : CubicOn s x₂)
    {H : ℝ} {Q : ℕ}
    (hbudget : (∫ t in (0 : ℝ)..1,
      (lagrangian (x₁ t) (deriv x₁ t) + lagrangian (x₂ t) (deriv x₂ t)) / 2) ≤ H)
    (hH : H - (S₁.speed ^ 2 + S₂.speed ^ 2) / 2 < 3 / 2 ^ Q) :
    2 ^ Q < 7654500000 * P ^ 6 :=
  panel_count_of_gap (s.ne_zero (by norm_num) hcover)
    (cubic_obstruction S₁ S₂ h₁ h₂ domain start contact stop finite s hcover cubic₁ cubic₂)
    hbudget hH

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap
