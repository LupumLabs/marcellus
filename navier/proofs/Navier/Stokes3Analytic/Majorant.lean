import Navier.Stokes3Analytic.Continuation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Integral majorants and the heat-mass inequality.

An integral majorant `R z ≤ R x + ∫_x^z f τ` with continuous `f` bounds the right Dini slope of
`R` by `f x`, through the fundamental theorem of calculus. Taking `f τ` to be the cubic error
polynomial at `R τ` discharges the slope hypotheses of the continuation lane. The heat-mass
inequality integrates a scalar Duhamel inequality with decay rate `a`. -/

namespace Navier.Stokes3Analytic.Majorant

open Set Filter Topology MeasureTheory Continuation

/-! ### Integral majorant to Dini slope -/

/-- A continuous time integrand bounds the right Dini slope at each `x ∈ [a, b)` by `f x`. -/
theorem slope_bound_of_integral_time {f R : ℝ → ℝ} {a b : ℝ}
    (continuous : ContinuousOn f (Icc a b))
    (majorant : ∀ x ∈ Icc a b, ∀ z ∈ Icc x b, R z ≤ R x + ∫ τ in x..z, f τ) :
    ∀ x ∈ Ico a b, ∀ q, f x < q → ∃ᶠ z in 𝓝[>] x, slope R x z < q := by
  intro x inside q above
  have hxb : x < b := inside.2
  have sub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left inside.1
  have G : ContinuousOn f (Icc x b) := continuous.mono sub
  have filter_eq : 𝓝[Icc x b] x = 𝓝[≥] x := nhdsWithin_Icc_eq_nhdsGE hxb
  have measurable : StronglyMeasurableAtFilter f (𝓝[>] x) := by
    refine StronglyMeasurableAtFilter.filter_mono ?_ (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rw [← filter_eq]
    exact G.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
  have within : ContinuousWithinAt f (Ioi x) x := by
    have := G x ⟨le_rfl, hxb.le⟩
    unfold ContinuousWithinAt at this ⊢
    rw [filter_eq] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have derivative : HasDerivWithinAt (fun z => R x + ∫ τ in x..z, f τ) (f x) (Ici x) x :=
    (intervalIntegral.integral_hasDerivWithinAt_right (a := x) (b := x)
      IntervalIntegrable.refl measurable within).const_add (R x)
  have frequent := derivative.liminf_right_slope_le above
  have near : ∀ᶠ z in 𝓝[>] x, z ∈ Ioc x b := Ioc_mem_nhdsGT hxb
  refine (frequent.and_eventually near).mono fun z ⟨lt, mem⟩ => lt_of_le_of_lt ?_ lt
  have bound := majorant x ⟨inside.1, hxb.le⟩ z ⟨mem.1.le, mem.2⟩
  rw [slope_def_field, slope_def_field, intervalIntegral.integral_same, add_zero]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith [mem.1])

/-- An integral majorant on `[a, b]` bounds the right Dini slope of `R` by `F (R x)` at every
`x ∈ [a, b)`. -/
theorem slope_bound_of_integral {F R : ℝ → ℝ} {a b : ℝ} (hF : Continuous F)
    (continuous : ContinuousOn R (Icc a b))
    (majorant : ∀ x ∈ Icc a b, ∀ z ∈ Icc x b, R z ≤ R x + ∫ τ in x..z, F (R τ)) :
    ∀ x ∈ Ico a b, ∀ q, F (R x) < q → ∃ᶠ z in 𝓝[>] x, slope R x z < q :=
  slope_bound_of_integral_time (hF.comp_continuousOn continuous) majorant

/-- The error polynomial is continuous in the radius. -/
theorem polynomial_continuous (nu D V ε : ℝ) : Continuous (polynomial nu D V ε) := by
  unfold polynomial
  fun_prop

/-- The slope hypothesis of `barrier_comparison` from an integral majorant with the error
polynomial. -/
theorem substep_slope_of_integral {nu D V ε h t₀ : ℝ} {R : ℝ → ℝ}
    (continuous : ContinuousOn R (Icc t₀ (t₀ + h)))
    (majorant : ∀ x ∈ Icc t₀ (t₀ + h), ∀ z ∈ Icc x (t₀ + h),
      R z ≤ R x + ∫ τ in x..z, polynomial nu D V ε (R τ)) :
    ∀ x ∈ Ico t₀ (t₀ + h), ∀ q, polynomial nu D V ε (R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q :=
  slope_bound_of_integral (polynomial_continuous nu D V ε) continuous majorant

/-- Barrier comparison and handoff on one substep from an integral majorant: `R ≤ b` on the
closed substep and `R (t₀ + h) ≤ r₁`. -/
theorem barrier_comparison_of_integral {nu D V ε r₀ r₁ b h t₀ : ℝ} {R : ℝ → ℝ}
    (viscous : 0 < nu) (damping : 0 ≤ D) (velocity : 0 ≤ V) (forcing : 0 ≤ ε) (radius : 0 ≤ r₀)
    (duration : 0 ≤ h) (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r₀)
    (majorant : ∀ x ∈ Icc t₀ (t₀ + h), ∀ z ∈ Icc x (t₀ + h),
      R z ≤ R x + ∫ τ in x..z, polynomial nu D V ε (R τ))
    (check : gronwallBound r₀ (rate nu D V b) ε h ≤ b)
    (handoff_check : gronwallBound r₀ (rate nu D V b) ε h ≤ r₁) :
    (∀ x ∈ Icc t₀ (t₀ + h), R x ≤ b) ∧ R (t₀ + h) ≤ r₁ := by
  have slope := substep_slope_of_integral continuous majorant
  exact ⟨fun x inside => (barrier_comparison viscous damping velocity forcing radius continuous
    initial slope check x inside).2, substep_handoff viscous damping velocity forcing radius
    duration continuous initial slope check handoff_check⟩

/-- The slope hypothesis of `Chain.continuation` from integral majorants on the substeps. -/
theorem Chain.slope_of_integral {nu : ℝ} {m : ℕ} (c : Chain nu m) {R : ℝ → ℝ}
    (continuous : ContinuousOn R (Icc (c.time 0) (c.time m)))
    (majorant : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h),
      ∀ z ∈ Icc x (c.time i + (c.step i).h),
      R z ≤ R x + ∫ τ in x..z, polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R τ)) :
    ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), ∀ q,
      polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q := fun i inside =>
  substep_slope_of_integral (continuous.mono (c.substep_subset inside)) (majorant i inside)

/-- The slope hypothesis of `Chain.bound_at` (and of `dini` in `restart_schema_of_chain`) from
continuity on `[time 0, t]` and integral majorants on the substeps cut at `t`. -/
theorem Chain.slope_before_of_integral {nu : ℝ} {m : ℕ} (c : Chain nu m) {R : ℝ → ℝ} {t : ℝ}
    (continuous : ContinuousOn R (Icc (c.time 0) t))
    (majorant : ∀ i < m, ∀ x ∈ Icc (c.time i) (min (c.time i + (c.step i).h) t),
      ∀ z ∈ Icc x (min (c.time i + (c.step i).h) t),
      R z ≤ R x + ∫ τ in x..z, polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R τ)) :
    ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < t → ∀ q,
      polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q := by
  intro i inside x within before
  have sub : Icc (c.time i) (min (c.time i + (c.step i).h) t) ⊆ Icc (c.time 0) t :=
    Icc_subset_Icc (c.time_mono (Nat.zero_le i) inside.le) (min_le_right _ _)
  exact slope_bound_of_integral (polynomial_continuous _ _ _ _) (continuous.mono sub)
    (majorant i inside) x ⟨within.1, lt_min within.2 before⟩

/-! ### With the convection factor -/

/-- The error polynomial with factor `C` is continuous in the radius. -/
theorem polynomialC_continuous (nu C D V ε : ℝ) : Continuous (polynomialC nu C D V ε) := by
  unfold polynomialC
  fun_prop

/-- `barrier_comparison_of_integral` with convection factor `0 < C`. -/
theorem barrier_comparison_of_integralC {nu C D V ε r₀ r₁ b h t₀ : ℝ} {R : ℝ → ℝ}
    (viscous : 0 < nu) (positive : 0 < C) (damping : 0 ≤ D) (velocity : 0 ≤ V)
    (forcing : 0 ≤ ε) (radius : 0 ≤ r₀)
    (duration : 0 ≤ h) (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r₀)
    (majorant : ∀ x ∈ Icc t₀ (t₀ + h), ∀ z ∈ Icc x (t₀ + h),
      R z ≤ R x + ∫ τ in x..z, polynomialC nu C D V ε (R τ))
    (check : gronwallBound r₀ (rateC nu C D V b) ε h ≤ b)
    (handoff_check : gronwallBound r₀ (rateC nu C D V b) ε h ≤ r₁) :
    (∀ x ∈ Icc t₀ (t₀ + h), R x ≤ b) ∧ R (t₀ + h) ≤ r₁ := by
  have slope := slope_bound_of_integral (polynomialC_continuous nu C D V ε) continuous majorant
  exact ⟨fun x inside => (barrier_comparisonC viscous positive damping velocity forcing radius
    continuous initial slope check x inside).2, substep_handoffC viscous positive damping
    velocity forcing radius duration continuous initial slope check handoff_check⟩

/-- `Chain.slope_before_of_integral` with per-substep convection factors. -/
theorem ChainC.slope_before_of_integral {nu : ℝ} {m : ℕ} (c : ChainC nu m) {R : ℝ → ℝ} {t : ℝ}
    (continuous : ContinuousOn R (Icc (c.time 0) t))
    (majorant : ∀ i < m, ∀ x ∈ Icc (c.time i) (min (c.time i + (c.step i).h) t),
      ∀ z ∈ Icc x (min (c.time i + (c.step i).h) t),
      R z ≤ R x + ∫ τ in x..z,
        polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R τ)) :
    ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < t → ∀ q,
      polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q := by
  intro i inside x within before
  have sub : Icc (c.time i) (min (c.time i + (c.step i).h) t) ⊆ Icc (c.time 0) t :=
    Icc_subset_Icc (c.time_mono (Nat.zero_le i) inside.le) (min_le_right _ _)
  exact slope_bound_of_integral (polynomialC_continuous _ _ _ _ _) (continuous.mono sub)
    (majorant i inside) x ⟨within.1, lt_min within.2 before⟩

/-! ### Heat mass -/

/-- Heat-mass inequality: a scalar Duhamel inequality with decay rate `a ≥ 0` on `[s, t]`
gives `x t + a ∫_s^t x ≤ x s + ∫_s^t n`. The source `n` is integrable and continuous off a
countable set. -/
theorem heat_mass {a s t : ℝ} {x n : ℝ → ℝ} {S : Set ℝ} (rate : 0 ≤ a) (ordered : s ≤ t)
    (hx : ContinuousOn x (Icc s t)) (hn : IntervalIntegrable n volume s t)
    (countable : S.Countable) (hc : ∀ r ∈ Ioo s t \ S, ContinuousAt n r)
    (duhamel : ∀ r ∈ Icc s t,
      x r ≤ Real.exp (-(a * (r - s))) * x s + ∫ τ in s..r, Real.exp (-(a * (r - τ))) * n τ) :
    x t + a * ∫ r in s..t, x r ≤ x s + ∫ τ in s..t, n τ := by
  set N : ℝ → ℝ := fun r => ∫ τ in s..r, Real.exp (a * τ) * n τ with N_def
  set P : ℝ → ℝ := fun r => Real.exp (a * s) * x s + N r with P_def
  set M : ℝ → ℝ := fun r =>
    Real.exp (-(a * (r - s))) * x s + ∫ τ in s..r, Real.exp (-(a * (r - τ))) * n τ with M_def
  have factor : ∀ r, M r = Real.exp (-(a * r)) * P r := by
    intro r
    have inner : (∫ τ in s..r, Real.exp (-(a * (r - τ))) * n τ) =
        Real.exp (-(a * r)) * N r := by
      rw [N_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    simp only [M_def, P_def, inner]
    rw [mul_add, ← mul_assoc, ← Real.exp_add]
    ring_nf
  have expo : Continuous fun τ : ℝ => Real.exp (a * τ) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have g_int : IntervalIntegrable (fun τ => Real.exp (a * τ) * n τ) volume s t :=
    hn.continuousOn_mul expo.continuousOn
  have g_on : IntegrableOn (fun τ => Real.exp (a * τ) * n τ) (Icc s t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ordered).mp g_int
  have N_cont : ContinuousOn N (Icc s t) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := s) (b := t)
      (μ := volume) (f := fun τ => Real.exp (a * τ) * n τ)
      (by rw [uIcc_of_le ordered]; exact g_on)
    rwa [uIcc_of_le ordered] at this
  have E_cont : Continuous fun r : ℝ => Real.exp (-(a * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have M_cont : ContinuousOn M (Icc s t) := by
    have : M = fun r => Real.exp (-(a * r)) * P r := funext factor
    rw [this]
    exact E_cont.continuousOn.mul (continuousOn_const.add N_cont)
  have derivative : ∀ r ∈ Ioo s t \ S, HasDerivAt M (n r - a * M r) r := by
    intro r ⟨inside, off⟩
    have N_deriv : HasDerivAt N (Real.exp (a * r) * n r) r := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · refine g_int.mono_set ?_
        rw [uIcc_of_le inside.1.le, uIcc_of_le ordered]
        exact Icc_subset_Icc_right inside.2.le
      · exact ⟨Ioo s t, Ioo_mem_nhds inside.1 inside.2,
          (g_on.mono_set Ioo_subset_Icc_self).aestronglyMeasurable⟩
      · exact expo.continuousAt.mul (hc r ⟨inside, off⟩)
    have E_deriv : HasDerivAt (fun r : ℝ => Real.exp (-(a * r)))
        (Real.exp (-(a * r)) * -(a * 1)) r :=
      (((hasDerivAt_id r).const_mul a).neg).exp
    have product := E_deriv.mul (N_deriv.const_add (Real.exp (a * s) * x s))
    refine (product.congr_of_eventuallyEq (Eventually.of_forall fun y => factor y)).congr_deriv ?_
    rw [factor r, P_def]
    have cancel : Real.exp (-(a * r)) * (Real.exp (a * r) * n r) = n r := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linear_combination cancel
  have hM_int : IntervalIntegrable M volume s t :=
    (M_cont.mono (by rw [uIcc_of_le ordered])).intervalIntegrable
  have hx_int : IntervalIntegrable x volume s t :=
    (hx.mono (by rw [uIcc_of_le ordered])).intervalIntegrable
  have ftc := integral_eq_of_hasDerivAt_off_countable_of_le M (fun r => n r - a * M r) ordered
    countable M_cont derivative (hn.sub (hM_int.const_mul a))
  rw [intervalIntegral.integral_sub hn (hM_int.const_mul a),
    intervalIntegral.integral_const_mul] at ftc
  have M_s : M s = x s := by simp [M_def]
  have compare : (∫ r in s..t, x r) ≤ ∫ r in s..t, M r :=
    intervalIntegral.integral_mono_on ordered hx_int hM_int duhamel
  have endpoint := duhamel t ⟨ordered, le_rfl⟩
  have scaled := mul_le_mul_of_nonneg_left compare rate
  change x t ≤ M t at endpoint
  nlinarith

/-- `heat_mass` for a source continuous on `[s, t]`. -/
theorem heat_mass_of_continuous {a s t : ℝ} {x n : ℝ → ℝ} (rate : 0 ≤ a) (ordered : s ≤ t)
    (hx : ContinuousOn x (Icc s t)) (hn : ContinuousOn n (Icc s t))
    (duhamel : ∀ r ∈ Icc s t,
      x r ≤ Real.exp (-(a * (r - s))) * x s + ∫ τ in s..r, Real.exp (-(a * (r - τ))) * n τ) :
    x t + a * ∫ r in s..t, x r ≤ x s + ∫ τ in s..t, n τ :=
  heat_mass rate ordered hx ((hn.mono (by rw [uIcc_of_le ordered])).intervalIntegrable)
    Set.countable_empty
    (fun r inside => hn.continuousAt (Icc_mem_nhds inside.1.1 inside.1.2)) duhamel

/-- Weighted sum of heat-mass inequalities over a countable family with nonnegative `x i`,
in `ℝ≥0∞` so that no summability hypothesis is needed. -/
theorem heat_mass_sum {ι : Type*} [Countable ι] {s t : ℝ} {w a : ι → ℝ} {x n : ι → ℝ → ℝ}
    {S : ι → Set ℝ} (weight : ∀ i, 0 ≤ w i) (rate : ∀ i, 0 ≤ a i) (ordered : s ≤ t)
    (hx : ∀ i, ContinuousOn (x i) (Icc s t)) (hn : ∀ i, IntervalIntegrable (n i) volume s t)
    (countable : ∀ i, (S i).Countable) (hc : ∀ i, ∀ r ∈ Ioo s t \ S i, ContinuousAt (n i) r)
    (x_nonneg : ∀ i, ∀ r ∈ Icc s t, 0 ≤ x i r)
    (duhamel : ∀ i, ∀ r ∈ Icc s t, x i r ≤ Real.exp (-(a i * (r - s))) * x i s +
      ∫ τ in s..r, Real.exp (-(a i * (r - τ))) * n i τ) :
    ∑' i, ENNReal.ofReal (w i * x i t) +
        ∫⁻ r in Ioc s t, ∑' i, ENNReal.ofReal (w i * a i * x i r) ≤
      ∑' i, ENNReal.ofReal (w i * x i s) +
        ∫⁻ r in Ioc s t, ∑' i, ENNReal.ofReal (w i * n i r) := by
  have upper : ∀ g : ℝ → ℝ, IntervalIntegrable g volume s t →
      ENNReal.ofReal (∫ r in s..t, g r) ≤ ∫⁻ r in Ioc s t, ENNReal.ofReal (g r) := by
    intro g integrable
    rw [intervalIntegral.integral_of_le ordered]
    have positive := integrable.1.pos_part
    calc ENNReal.ofReal (∫ r in Ioc s t, g r)
        ≤ ENNReal.ofReal (∫ r in Ioc s t, max (g r) 0) :=
          ENNReal.ofReal_le_ofReal (integral_mono integrable.1 positive fun r => le_max_left _ _)
      _ = ∫⁻ r in Ioc s t, ENNReal.ofReal (max (g r) 0) :=
          ofReal_integral_eq_lintegral_ofReal positive
            (Eventually.of_forall fun r => le_max_right _ _)
      _ = ∫⁻ r in Ioc s t, ENNReal.ofReal (g r) := by
          refine lintegral_congr fun r => ?_
          rcases le_total (g r) 0 with neg | pos
          · rw [max_eq_right neg, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos neg]
          · rw [max_eq_left pos]
  have lift : ∀ g : ℝ → ℝ, ContinuousOn g (Icc s t) → (∀ r ∈ Icc s t, 0 ≤ g r) →
      ∫⁻ r in Ioc s t, ENNReal.ofReal (g r) = ENNReal.ofReal (∫ r in s..t, g r) := by
    intro g continuous nonneg
    rw [intervalIntegral.integral_of_le ordered]
    refine (ofReal_integral_eq_lintegral_ofReal
      (continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_).symm
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun r inside => nonneg r (Ioc_subset_Icc_self inside))
  have measurable : ∀ g : ℝ → ℝ, IntervalIntegrable g volume s t →
      AEMeasurable (fun r => ENNReal.ofReal (g r)) (volume.restrict (Ioc s t)) := fun g h =>
    ENNReal.measurable_ofReal.comp_aemeasurable h.1.aestronglyMeasurable.aemeasurable
  have cx : ∀ i, ContinuousOn (fun r => w i * a i * x i r) (Icc s t) := fun i =>
    continuousOn_const.mul (hx i)
  have ix : ∀ i, IntervalIntegrable (fun r => w i * a i * x i r) volume s t := fun i =>
    ((cx i).mono (by rw [uIcc_of_le ordered])).intervalIntegrable
  have cn : ∀ i, IntervalIntegrable (fun r => w i * n i r) volume s t := fun i =>
    (hn i).const_mul (w i)
  have px : ∀ i, ∀ r ∈ Icc s t, 0 ≤ w i * a i * x i r := fun i r inside =>
    mul_nonneg (mul_nonneg (weight i) (rate i)) (x_nonneg i r inside)
  rw [lintegral_tsum fun i => measurable _ (ix i), lintegral_tsum fun i => measurable _ (cn i),
    ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lift _ (cx i) (px i)]
  refine le_trans ?_ (add_le_add_right (upper _ (cn i)) _)
  have finish : t ∈ Icc s t := ⟨ordered, le_rfl⟩
  rw [← ENNReal.ofReal_add (mul_nonneg (weight i) (x_nonneg i t finish))
      (intervalIntegral.integral_nonneg ordered (px i))]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have scalar := heat_mass (rate i) ordered (hx i) (hn i) (countable i) (hc i) (duhamel i)
  have scaled := mul_le_mul_of_nonneg_left scalar (weight i)
  linarith [scaled]

end Navier.Stokes3Analytic.Majorant

/-- info: 'Navier.Stokes3Analytic.Majorant.slope_bound_of_integral_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.slope_bound_of_integral_time

/-- info: 'Navier.Stokes3Analytic.Majorant.slope_bound_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.slope_bound_of_integral

/-- info: 'Navier.Stokes3Analytic.Majorant.polynomial_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.polynomial_continuous

/-- info: 'Navier.Stokes3Analytic.Majorant.substep_slope_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.substep_slope_of_integral

/-- info: 'Navier.Stokes3Analytic.Majorant.barrier_comparison_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.barrier_comparison_of_integral

/-- info: 'Navier.Stokes3Analytic.Majorant.Chain.slope_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.Chain.slope_of_integral

/-- info: 'Navier.Stokes3Analytic.Majorant.Chain.slope_before_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.Chain.slope_before_of_integral

/-- info: 'Navier.Stokes3Analytic.Majorant.heat_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.heat_mass

/-- info: 'Navier.Stokes3Analytic.Majorant.heat_mass_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.heat_mass_of_continuous

/-- info: 'Navier.Stokes3Analytic.Majorant.heat_mass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.heat_mass_sum

/-- info: 'Navier.Stokes3Analytic.Majorant.polynomialC_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.polynomialC_continuous

/-- info: 'Navier.Stokes3Analytic.Majorant.barrier_comparison_of_integralC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.barrier_comparison_of_integralC

/-- info: 'Navier.Stokes3Analytic.Majorant.ChainC.slope_before_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Majorant.ChainC.slope_before_of_integral
