import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Interior

/-! # The calibrated stop routes are the unique minimizers

Take coefficients admissible on `[0, 1]` with unit total rise. Let a competitor on `[0, T]` be
absolutely continuous from `(0, 0)` in the unit square with forward rates and integrable form,
reach `(1, 1)` at `τ`, and cost no more than the calibrated bound `ℓ²/τ`. Then the second slab
costs nothing, so the competitor is stationary there. On the first
slab the defect identity `∫ L - ℓ²/τ = ∫ (√L - λ)² + 2λ (∫ √L - ℓ)`, `λ = ℓ/τ`, forces constant
metric speed `λ` and equality in the calibration almost everywhere. By strict minimization of
`F - su` equality means `x₂' = u_s(x₁) x₁'`, so `x₂ = Y(x₁)` with `Y = ∫ u_s`. Constant speed then
gives `Φ(x₁(t)) = λ t` for the metric arclength `Φ`, so `x₁` is the clock. The competitor is the
calibrated route on `[0, T]`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration

open PotentialLower (Coord rate AC)

noncomputable section

namespace Route

open Slope

/-! ## Pointwise equality cases -/

theorem form_eq_zero {a b c : ℝ} (h : Elliptic a b c) {v : Coord}
    (z : a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2 = 0) : v = (0, 0) := by
  have pa := h.pos
  have hd : 0 < a * c - b ^ 2 := by linarith [h.det]
  have e : a * (a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2) =
      (a * v.1 + b * v.2) ^ 2 + (a * c - b ^ 2) * v.2 ^ 2 := by ring
  rw [z, mul_zero] at e
  have q₁ := sq_nonneg (a * v.1 + b * v.2)
  have q₂ := mul_nonneg hd.le (sq_nonneg v.2)
  have h₂ : v.2 = 0 := by
    have : (a * c - b ^ 2) * v.2 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hd.ne')
  have h₁ : v.1 = 0 := by
    have : (a * v.1 + b * v.2) ^ 2 = 0 := by linarith
    rw [h₂, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left pa.ne'
  exact Prod.ext h₁ h₂

/-- Along the graph, `√(vᵀGv) = v₁ F(u)` when `v₂ = u v₁` and `v₁ ≥ 0`. -/
theorem sqrt_form_graph (a b c : ℝ) {u : ℝ} {v : Coord} (hv : 0 ≤ v.1) (hu : v.2 = u * v.1) :
    Real.sqrt (a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2) = v.1 * length a b c u := by
  rw [hu, show a * v.1 ^ 2 + 2 * b * v.1 * (u * v.1) + c * (u * v.1) ^ 2 =
    v.1 ^ 2 * quad a b c u by unfold quad; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv]
  rfl

/-- Equality in the pointwise calibration with `φ = min (F - su)` forces `v₂ = u_s v₁`. -/
theorem calibration_eq {a b c s : ℝ} (h : Elliptic a b c) (hs : s ^ 2 < c) {v : Coord}
    (h₁ : 0 ≤ v.1) (h₂ : 0 ≤ v.2)
    (eq : Real.sqrt (a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2) =
      cost a b c s * v.1 + s * v.2) : v.2 = slope a b c s * v.1 := by
  have hc := h.c_pos
  have hsc : s < Real.sqrt c := by
    rcases le_or_gt s 0 with h0 | h0
    · exact h0.trans_lt (Real.sqrt_pos.2 hc)
    · exact (Real.lt_sqrt h0.le).2 hs
  rcases h₁.eq_or_lt with z | pos
  · rw [← z] at eq ⊢
    rw [show a * 0 ^ 2 + 2 * b * 0 * v.2 + c * v.2 ^ 2 = c * v.2 ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h₂] at eq
    have : (Real.sqrt c - s) * v.2 = 0 := by linarith
    rw [mul_zero]
    exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 hsc).ne'
  · set u := v.2 / v.1
    have hu : 0 ≤ u := div_nonneg h₂ pos.le
    have vu : v.2 = u * v.1 := by simp only [u]; field_simp
    rw [sqrt_form_graph a b c pos.le vu, vu] at eq
    have key : length a b c u - s * u = cost a b c s := by
      have := eq
      field_simp at this ⊢
      nlinarith [this]
    by_contra hne
    have ne : u ≠ slope a b c s := by
      intro e
      exact hne (by rw [vu, e])
    have := h.cost_lt hs hu ne
    linarith

/-! ## Primitives along absolutely continuous paths -/

theorem primitive_lipschitz {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => ∫ y in (0 : ℝ)..x, frozen g y) := by
  have hc := frozen_continuous hg
  have hd (x : ℝ) : HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, frozen g y) (frozen g x) x :=
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨M.toNNReal, lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
    fun x => ?_⟩
  rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hM _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans (le_max_left _ _)

/-- `Ψ(f(t))` with `Ψ' = g` frozen outside `[0, 1]` is absolutely continuous along an absolutely
continuous `f`, with derivative `g(f) f'` almost everywhere where `f` stays in `[0, 1]`. -/
theorem primitive_chain {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : AbsolutelyContinuousOnInterval f t₀ t₁) :
    AbsolutelyContinuousOnInterval (fun t => ∫ y in (0 : ℝ)..f t, frozen g y) t₀ t₁ ∧
      ∀ᵐ t, t ∈ uIcc t₀ t₁ → f t ∈ Icc (0 : ℝ) 1 →
        HasDerivAt (fun t => ∫ y in (0 : ℝ)..f t, frozen g y) (g (f t) * deriv f t) t := by
  obtain ⟨K, hK⟩ := primitive_lipschitz hg
  refine ⟨ac_comp_lipschitz hK hf, ?_⟩
  filter_upwards [hf.ae_differentiableAt] with t ht hmem hrange
  have hd : HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, frozen g y) (frozen g (f t)) (f t) :=
    ((frozen_continuous hg).integral_hasStrictDerivAt 0 (f t)).hasDerivAt
  rw [← frozen_eq (φ := g) hrange]
  exact hd.comp t (ht hmem).hasDerivAt

/-! ## Uniqueness -/

namespace Admissible

variable {a b c : ℝ → ℝ} {s : ℝ}

/-- A competitor absolutely continuous from `(0, 0)` in the unit square with forward rates and
integrable form, reaching `(1, 1)` at `τ` with form integral at most `ℓ²/τ`, is the calibrated
route on `[0, T]`. -/
theorem unique (h : Admissible a b c s) {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T)
    (rise : ∫ x in (0 : ℝ)..1, slopeAt a b c s x = 1) {r : ℝ → Coord} (hr : AC r 0 T)
    (start : r 0 = (0, 0)) (hit : r τ = (1, 1))
    (states : ∀ t ∈ Icc (0 : ℝ) T, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => form a b c (r t) (rate r t)) (Ioc 0 T))
    (minimal : ∫ t in (0 : ℝ)..T, form a b c (r t) (rate r t) ≤ (arc a b c s 1) ^ 2 / τ) :
    ∀ t ∈ Icc (0 : ℝ) T, r t = h.route τ t := by
  set L := fun t => form a b c (r t) (rate r t) with hL
  set ℓ := arc a b c s 1 with hℓ
  have ℓpos : 0 < ℓ := h.ell_pos
  have ellEq : ℓ = (∫ x in (0 : ℝ)..1, costAt a b c s x) + s := by
    rw [hℓ, h.ell_eq, rise, mul_one]
  have x₁mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (r t).1 ∈ Icc (0 : ℝ) 1 := (states t ht).1
  have Lpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ L t := by
    have hx := x₁mem t ht
    exact form_nonneg (h.elliptic _ hx).pos (h.elliptic _ hx).det _
  have T0 : (0 : ℝ) ≤ T := hτ.le.trans hT.le
  have subL : uIcc (0 : ℝ) τ ⊆ uIcc 0 T := by
    rw [uIcc_of_le hτ.le, uIcc_of_le T0]
    exact Icc_subset_Icc le_rfl hT.le
  have subR : uIcc τ T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT.le, uIcc_of_le T0]
    exact Icc_subset_Icc hτ.le le_rfl
  have acL : AC r 0 τ := hr.mono subL
  have acR : AC r τ T := hr.mono subR
  have finL : IntegrableOn L (Ioc 0 τ) := finite.mono_set (Ioc_subset_Ioc le_rfl hT.le)
  have finR : IntegrableOn L (Ioc τ T) := finite.mono_set (Ioc_subset_Ioc hτ.le le_rfl)
  have fwL : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) τ), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2 :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hT.le) forward
  have statesL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : (r t).1 ∈ Icc (0 : ℝ) 1 :=
    x₁mem t ⟨ht.1, ht.2.trans hT.le⟩
  have lower : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u, 0 ≤ u →
      costAt a b c s x ≤ Real.sqrt (a x + 2 * b x * u + c x * u ^ 2) - s * u :=
    fun x hx u hu => (h.elliptic x hx).cost_le (h.below x hx) hu
  have vertical : ∀ x ∈ Icc (0 : ℝ) 1, s ≤ Real.sqrt (c x) := fun x hx => by
    rcases le_or_gt s 0 with h0 | h0
    · exact h0.trans (Real.sqrt_nonneg _)
    · exact ((Real.lt_sqrt h0.le).2 (h.below x hx)).le
  -- The first slab costs at least `ℓ²/τ`, the second nothing less than zero.
  have actL := calibration_action hτ h.cost_continuousOn lower vertical
    (fun x hx => ⟨(h.elliptic x hx).pos, (h.elliptic x hx).det⟩) (by rw [← ellEq]; exact ℓpos.le)
    acL start hit statesL fwL finL
  rw [← ellEq, sub_zero] at actL
  have iL := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).2 finL
  have iR := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 finR
  have R0 : 0 ≤ ∫ t in τ..T, L t :=
    intervalIntegral.integral_nonneg hT.le fun t ht => Lpos t ⟨hτ.le.trans ht.1, ht.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR] at minimal
  have zeroR : ∫ t in τ..T, L t = 0 := by linarith
  have exactL : ∫ t in (0 : ℝ)..τ, L t = ℓ ^ 2 / τ := by linarith
  -- The second slab is stationary.
  have aeR : L =ᵐ[volume.restrict (Ioc τ T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
        Lpos t ⟨hτ.le.trans ht.1.le, ht.2⟩)) iR).1 zeroR
  have rateR : ∀ᵐ t ∂volume.restrict (Ioc τ T), rate r t = (0, 0) := by
    filter_upwards [aeR, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    have hx := x₁mem t ⟨hτ.le.trans hmem.1.le, hmem.2⟩
    exact form_eq_zero (h.elliptic _ hx) ht
  have stayR₁ := affine_of_ae_deriv hT.le acR.first
    (rateR.mono fun t ht => congrArg Prod.fst ht)
  have stayR₂ := affine_of_ae_deriv hT.le acR.second
    (rateR.mono fun t ht => congrArg Prod.snd ht)
  -- First slab: square integrability of the metric speed.
  set σ := fun t => Real.sqrt (L t) with hσ
  have σInt : IntegrableOn σ (Ioc 0 τ) := by
    have dom : IntegrableOn (fun t => (1 + L t) / 2) (Ioc 0 τ) :=
      ((integrableOn_const measure_Ioc_lt_top.ne).add finL).div_const 2
    refine dom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      finL.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
    have h0 := Lpos t ⟨hmem.1.le, hmem.2.trans hT.le⟩
    have sq := Real.sq_sqrt h0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [sq_nonneg (Real.sqrt (L t) - 1)]
  have σi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).2 σInt
  have len := calibration_length hτ.le h.cost_continuousOn lower vertical acL start hit statesL
    fwL σInt
  rw [← ellEq] at len
  set lam := ℓ / τ with hlam
  have lampos : 0 < lam := div_pos ℓpos hτ
  -- Defect: `∫ (L - 2λσ + λ²) = 2λ (ℓ - ∫ σ) ≤ 0` with a nonnegative integrand.
  have defect : ∫ t in (0 : ℝ)..τ, (L t - 2 * lam * σ t + lam ^ 2) =
      2 * lam * (ℓ - ∫ t in (0 : ℝ)..τ, σ t) := by
    rw [intervalIntegral.integral_add (iL.sub (σi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub iL (σi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, exactL, hlam]
    field_simp
    ring
  have defNonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : 0 ≤ L t - 2 * lam * σ t + lam ^ 2 := by
    have sq := Real.sq_sqrt (Lpos t ⟨ht.1, ht.2.trans hT.le⟩)
    simp only [hσ]
    nlinarith [sq_nonneg (Real.sqrt (L t) - lam)]
  have defInt : IntervalIntegrable (fun t => L t - 2 * lam * σ t + lam ^ 2) volume 0 τ :=
    (iL.sub (σi.const_mul _)).add intervalIntegrable_const
  have defZero : ∫ t in (0 : ℝ)..τ, (L t - 2 * lam * σ t + lam ^ 2) = 0 := by
    have p := intervalIntegral.integral_nonneg (μ := volume) hτ.le defNonneg
    rw [defect] at p ⊢
    nlinarith
  have σℓ : ∫ t in (0 : ℝ)..τ, σ t = ℓ := by
    rw [defect] at defZero
    have := (mul_eq_zero.1 defZero).resolve_left (by positivity)
    linarith
  have speed : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) τ), σ t = lam := by
    have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hτ.le
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
        defNonneg t ⟨ht.1.le, ht.2⟩)) defInt).1 defZero
    filter_upwards [ae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    have sq := Real.sq_sqrt (Lpos t ⟨hmem.1.le, hmem.2.trans hT.le⟩)
    simp only [Pi.zero_apply, hσ] at ht ⊢
    nlinarith [sq_nonneg (Real.sqrt (L t) - lam)]
  -- Equality in the calibration almost everywhere.
  obtain ⟨g, gi, gv, ge⟩ := potential_chain h.cost_continuousOn acL.first
    (by rw [start]) (by rw [hit])
  have i₂ := acL.second.intervalIntegrable_deriv
  have gsum : ∫ t in (0 : ℝ)..τ, (g t + s * deriv (fun u => (r u).2) t) = ℓ := by
    rw [intervalIntegral.integral_add gi (i₂.const_mul s), intervalIntegral.integral_const_mul,
      acL.second.integral_deriv_eq_sub, gv, start, hit, ellEq]
    simp
  have ge' := (ae_restrict_iff' measurableSet_Ioc).2 (ge.mono fun t h' hmem =>
    h' (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self hmem))
  have below : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) τ),
      g t + s * deriv (fun u => (r u).2) t ≤ σ t := by
    filter_upwards [ge', fwL, ae_restrict_mem measurableSet_Ioc] with t hg hf hmem
    have hx := statesL t (Ioc_subset_Icc_self hmem)
    rw [hg hx]
    exact calibration_pointwise (lower _ hx) (vertical _ hx) hf.1 hf.2
  have eqae : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) τ),
      σ t = g t + s * deriv (fun u => (r u).2) t := by
    have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hτ.le
      (below.mono fun t ht => sub_nonneg.2 ht) (σi.sub (gi.add (i₂.const_mul s)))).1 (by
        rw [intervalIntegral.integral_sub σi (gi.add (i₂.const_mul s)), σℓ, gsum, sub_self])
    filter_upwards [ae] with t ht
    simp only [Pi.zero_apply] at ht
    linarith
  -- The rates follow the calibrated slope.
  have follow : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) τ),
      (rate r t).2 = slopeAt a b c s (r t).1 * (rate r t).1 := by
    filter_upwards [eqae, ge', fwL, ae_restrict_mem measurableSet_Ioc] with t he hg hf hmem
    have hx := statesL t (Ioc_subset_Icc_self hmem)
    rw [hg hx] at he
    exact calibration_eq (h.elliptic _ hx) (h.below _ hx) hf.1 hf.2 he
  -- The height follows `Y(x₁)`.
  obtain ⟨acY, dY⟩ := primitive_chain h.slope_continuousOn acL.first
  have heightEq : ∀ t ∈ Icc (0 : ℝ) τ, (r t).2 = height a b c s (r t).1 := by
    have diff := (acL.second.sub acY)
    have d0 := affine_of_ae_deriv (c := 0) hτ.le diff (by
      have dY' := (ae_restrict_iff' measurableSet_Ioc).2 (dY.mono fun t h' hmem =>
        h' (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self hmem))
      have d₂ := (ae_restrict_iff' measurableSet_Ioc).2 (acL.second.ae_differentiableAt.mono
        fun t h' hmem => h' (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self hmem))
      filter_upwards [dY', d₂, follow, ae_restrict_mem measurableSet_Ioc] with t hy h2 hfol hmem
      have hx := statesL t (Ioc_subset_Icc_self hmem)
      rw [deriv_sub h2 (hy hx).differentiableAt, (hy hx).deriv]
      change (rate r t).2 - _ = 0
      rw [hfol]
      exact sub_self _)
    intro t ht
    have e := d0 t ht
    simp only [Pi.sub_apply, start, zero_mul, add_zero, intervalIntegral.integral_same,
      sub_zero] at e
    unfold height
    linarith
  -- Constant metric speed runs `x₁` on the clock.
  obtain ⟨acΦ, dΦ⟩ := primitive_chain h.speed_continuousOn acL.first
  have arcEq : ∀ t ∈ Icc (0 : ℝ) τ, arc a b c s (r t).1 = lam * t := by
    have d1 := affine_of_ae_deriv (c := lam) hτ.le acΦ (by
      have dΦ' := (ae_restrict_iff' measurableSet_Ioc).2 (dΦ.mono fun t h' hmem =>
        h' (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self hmem))
      filter_upwards [dΦ', speed, follow, fwL, ae_restrict_mem measurableSet_Ioc] with
        t hd hsp hfol hf hmem
      have hx := statesL t (Ioc_subset_Icc_self hmem)
      rw [(hd hx).deriv]
      have g := sqrt_form_graph (a (r t).1) (b (r t).1) (c (r t).1) hf.1 hfol
      change Real.sqrt (form a b c (r t) (rate r t)) = lam at hsp
      unfold form at hsp
      rw [g] at hsp
      change speedAt a b c s (r t).1 * (rate r t).1 = lam
      unfold speedAt
      linarith)
    intro t ht
    have e := d1 t ht
    rw [start] at e
    simp only [intervalIntegral.integral_same, sub_zero, zero_add] at e
    unfold arc
    linarith
  intro t ht
  rcases le_or_gt t τ with hle | hgt
  · have m : t ∈ Icc (0 : ℝ) τ := ⟨ht.1, hle⟩
    have cl : (r t).1 = h.clock τ t := by
      rw [clock, ← h.arcIso_symm_arc (r t).1, arcEq t m, hlam]
      congr 1
      ring
    rw [h.route_left hle, ← cl, ← heightEq t m]
  · rw [h.route_right hgt]
    have e₁ := stayR₁ t ⟨hgt.le, ht.2⟩
    have e₂ := stayR₂ t ⟨hgt.le, ht.2⟩
    rw [hit] at e₁ e₂
    exact Prod.ext (by simpa using e₁) (by simpa using e₂)

private theorem const_integral {f : ℝ → ℝ} {p q c : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Ioo p q, f t = c) :
    IntervalIntegrable f volume p q ∧ ∫ t in p..q, f t = c * (q - p) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc p q)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne q] with t hq ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hq⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hpq (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The calibrated route costs its bound: the form integrates to `ℓ²/τ` on `[0, T]`. -/
theorem route_form_integral (h : Admissible a b c s) {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T)
    (rise : ∫ x in (0 : ℝ)..1, slopeAt a b c s x = 1) :
    IntegrableOn (fun t => form a b c (h.route τ t) (rate (h.route τ) t)) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, form a b c (h.route τ t) (rate (h.route τ) t) =
        (arc a b c s 1) ^ 2 / τ := by
  obtain ⟨-, -, -, -, -, -, -, -, formEq, after⟩ := h.route_spec hτ hT rise
  obtain ⟨iL, vL⟩ := const_integral hτ.le formEq
  obtain ⟨iR, vR⟩ := const_integral
    (f := fun t => form a b c (h.route τ t) (rate (h.route τ) t)) (c := 0) hT.le fun t ht => by
    rw [after t ht]
    simp [form]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ.le.trans hT.le)).1 (iL.trans iR),
    ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
  field_simp
  ring

end Admissible

end Route

namespace Boundary

open Route Slope

/-- Uniqueness (Part 2). With unit rise, every competitor of `edge_lower` costing no more than
the calibrated route is that route on `[0, 1]`. -/
theorem edge_unique {s : ℝ}
    (rise : ∫ x in (0 : ℝ)..1, edgeSlope s x = 1) (h : Admissible ga gb gc s) {r : ℝ → Coord}
    (hr : AC r 0 1) (start : r 0 = (0, 0))
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 2)).1 + (r (1 / 2)).2 = 2)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
      ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1))) (Ioc 0 1))
    (minimal : ∫ t in (0 : ℝ)..1, (((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
        ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1))) ≤
      ∫ t in (0 : ℝ)..1, (((rate (h.route (1 / 2)) t).1 ^ 2 +
        (rate (h.route (1 / 2)) t).2 ^ 2) / 64 + ((rate (h.route (1 / 2)) t).1 +
        3 * (rate (h.route (1 / 2)) t).2) ^ 2 / (64 * (1 + 9 * (h.route (1 / 2) t).1)))) :
    ∀ t ∈ Icc (0 : ℝ) 1, r t = h.route (1 / 2) t := by
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨-, -, -, -, rmem, -, -, -, -, -⟩ := h.route_spec hτ h1 rise
  obtain ⟨-, routeCost⟩ := h.route_form_integral hτ h1 rise
  have half : r (1 / 2) = (1, 1) := by
    have m := states (1 / 2) (by norm_num)
    exact Prod.ext (by linarith [m.1.2, m.2.2]) (by linarith [m.1.2, m.2.2])
  have conv (q : ℝ → Coord) (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      ∫ t in (0 : ℝ)..1, (((rate q t).1 ^ 2 + (rate q t).2 ^ 2) / 64 +
        ((rate q t).1 + 3 * (rate q t).2) ^ 2 / (64 * (1 + 9 * (q t).1))) =
      (∫ t in (0 : ℝ)..1, form ga gb gc (q t) (rate q t)) / 64 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact edge_action_eq (hq t ht).1.1
  rw [conv r states, conv _ rmem, routeCost] at minimal
  have formFin : IntegrableOn (fun t => form ga gb gc (r t) (rate r t)) (Ioc 0 1) := by
    refine IntegrableOn.congr_fun (finite.const_mul 64) (fun t ht => ?_) measurableSet_Ioc
    rw [edge_action_eq (states t (Ioc_subset_Icc_self ht)).1.1]
    ring
  exact h.unique hτ h1 rise hr start half states forward formFin (by linarith)

end Boundary

namespace Interior

open Route Slope

/-- Uniqueness (Part 3). With unit rise, every competitor of `mid_lower` costing no more than the
calibrated route is that route on `[0, 1]`. -/
theorem mid_unique {s : ℝ}
    (rise : ∫ x in (0 : ℝ)..1, midSlope s x = 1) (h : Admissible ia ib ic s) {r : ℝ → Coord}
    (hr : AC r 0 1) (start : r 0 = (0, 0))
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 2)).1 + (r (1 / 2)).2 = 2)
    (finite : IntegrableOn (fun t => (101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
      (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
      (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
      (32768 * (17 - 16 * (r t).1))) (Ioc 0 1))
    (minimal : ∫ t in (0 : ℝ)..1, ((101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
        (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
        (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
        (32768 * (17 - 16 * (r t).1))) ≤
      ∫ t in (0 : ℝ)..1, ((101 * (rate (h.route (1 / 2)) t).1 ^ 2 +
        20 * (rate (h.route (1 / 2)) t).1 * (rate (h.route (1 / 2)) t).2 +
        (rate (h.route (1 / 2)) t).2 ^ 2) / 32768 +
        (40 * (rate (h.route (1 / 2)) t).1 - (rate (h.route (1 / 2)) t).2) ^ 2 /
        (32768 * (1 + 16 * (h.route (1 / 2) t).1)) +
        (40 * (rate (h.route (1 / 2)) t).1 - (rate (h.route (1 / 2)) t).2) ^ 2 /
        (32768 * (17 - 16 * (h.route (1 / 2) t).1)))) :
    ∀ t ∈ Icc (0 : ℝ) 1, r t = h.route (1 / 2) t := by
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨-, -, -, -, rmem, -, -, -, -, -⟩ := h.route_spec hτ h1 rise
  obtain ⟨-, routeCost⟩ := h.route_form_integral hτ h1 rise
  have half : r (1 / 2) = (1, 1) := by
    have m := states (1 / 2) (by norm_num)
    exact Prod.ext (by linarith [m.1.2, m.2.2]) (by linarith [m.1.2, m.2.2])
  have conv (q : ℝ → Coord) (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      ∫ t in (0 : ℝ)..1, ((101 * (rate q t).1 ^ 2 + 20 * (rate q t).1 * (rate q t).2 +
        (rate q t).2 ^ 2) / 32768 + (40 * (rate q t).1 - (rate q t).2) ^ 2 /
        (32768 * (1 + 16 * (q t).1)) + (40 * (rate q t).1 - (rate q t).2) ^ 2 /
        (32768 * (17 - 16 * (q t).1))) =
      (∫ t in (0 : ℝ)..1, form ia ib ic (q t) (rate q t)) / 32768 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact mid_action_eq (hq t ht).1
  rw [conv r states, conv _ rmem, routeCost] at minimal
  have formFin : IntegrableOn (fun t => form ia ib ic (r t) (rate r t)) (Ioc 0 1) := by
    refine IntegrableOn.congr_fun (finite.const_mul 32768) (fun t ht => ?_) measurableSet_Ioc
    rw [mid_action_eq (states t (Ioc_subset_Icc_self ht)).1]
    ring
  exact h.unique hτ h1 rise hr start half states forward formFin (by linarith)

end Interior

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration
