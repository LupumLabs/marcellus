import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Family

/-! # Exponents of the two-cell family

Compare the minimizer for `B_ε = (1, ε²)` with the one for `B₀ = (1, 0)`, which is `(t, 0)`.
Norms on `Coord` are the max norm, so `‖B_ε - B₀‖ = ε²`. The second rate of the perturbed
minimizer starts at `kε` and decays linearly to `0` at `t* = 2ε/k`; the first rate stays within
`ε²` of `1`. Hence, as two-sided bounds:
* velocity in essential sup on `(0, 1]`: at most `ε` almost everywhere and at least
  `kε - k²t/2` for `t < t*`, so of order `‖ΔB‖^(1/2)`; no Lipschitz constant exists;
* velocity in `L²`: the squared distance lies in `[(2k/3)ε³, (2k/3)ε³ + ε⁴]`, of order
  `‖ΔB‖^(3/2)`, so the `L²` distance is of order `‖ΔB‖^(3/4)`;
* position: within `‖ΔB‖` of the minimizer for `B₀` at every time, with equality at `t = 1`.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

open PotentialLower (Coord rate AC)

noncomputable section

variable {ε : ℝ}

theorem zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩

theorem speed_zero : speed 0 = 1 := by norm_num [speed]

theorem stopTime_zero : stopTime 0 = 0 := by simp [stopTime]

/-- The unperturbed minimizer is `(t, 0)` on `[0, 1]`. -/
theorem route_zero_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : route 0 t = (t, 0) := by
  rw [route_right zero_mem (by rw [stopTime_zero]; exact ht.1)]
  simp [stopPiece, speed_zero]

theorem route_zero_rate {t : ℝ} (ht : 0 < t) : rate (route 0) t = (1, 0) := by
  rw [route_rate_right (by rw [stopTime_zero]; exact ht), speed_zero]
  norm_num

theorem norm_endpoint (ε : ℝ) : ‖((1 : ℝ), ε ^ 2) - (1, 0)‖ = ε ^ 2 := by
  rw [Prod.mk_sub_mk, Prod.norm_def]
  simp [sq_nonneg]

/-- Paths that agree on `[0, 1]` have the same rates on `(0, 1)`. -/
theorem rate_congr {r s : ℝ → Coord} (h : ∀ t ∈ Icc (0 : ℝ) 1, r t = s t) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : rate r t = rate s t := by
  have near : r =ᶠ[nhds t] s :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu => h u ⟨hu.1.le, hu.2.le⟩
  have c₁ : (fun u => (r u).1) =ᶠ[nhds t] fun u => (s u).1 :=
    near.mono fun _ hs => congrArg Prod.fst hs
  have c₂ : (fun u => (r u).2) =ᶠ[nhds t] fun u => (s u).2 :=
    near.mono fun _ hs => congrArg Prod.snd hs
  simp only [rate, c₁.deriv_eq, c₂.deriv_eq]

theorem minimizer_eq (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r : ℝ → Coord}
    (hr : IsMinimizer (1, ε ^ 2) r) : ∀ t ∈ Icc (0 : ℝ) 1, r t = route ε t :=
  (family_minimizer hε).2.2 r hr

theorem minimizer_zero_eq {r : ℝ → Coord} (hr : IsMinimizer (1, 0) r) :
    ∀ t ∈ Icc (0 : ℝ) 1, r t = (t, 0) := by
  have h : IsMinimizer (1, (0 : ℝ) ^ 2) r := by simpa using hr
  intro t ht
  rw [minimizer_eq zero_mem h t ht, route_zero_apply ht]

/-- For `ε ∈ [0, 1/4]` and minimizers `r` for `(1, ε²)`, `r₀` for `(1, 0)`, the rate gap in
closed form, almost everywhere on `(0, 1]`. -/
theorem gap_ae (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r r₀ : ℝ → Coord}
    (hr : IsMinimizer (1, ε ^ 2) r) (h₀ : IsMinimizer (1, 0) r₀) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      rate r t - rate r₀ t = (speed ε * (1 + (route ε t).2) - 1, max 0 (costate ε t) / 2) := by
  have e := minimizer_eq hε hr
  have e₀ := minimizer_zero_eq h₀
  filter_upwards [route_rate_ae hε, ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with t h hm h1
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 h1⟩
  rw [rate_congr e ht, rate_congr (s := fun u => (u, 0)) e₀ ht]
  have id : rate (fun u : ℝ => ((u, 0) : Coord)) t = (1, 0) :=
    rate_of_hasDerivAt ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
  rw [id, Prod.mk_sub_mk, h.1, h.2, sub_zero]

theorem first_gap (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |speed ε * (1 + (route ε t).2) - 1| ≤ ε ^ 2 := by
  obtain ⟨y0, y1, -, -⟩ := route_bounds hε ht
  have hk := speed_pos hε
  have hs := speed_sub_one hε
  have hm := speed_mul ε
  have c : 2 / 3 * ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε, hε.1, hε.2]
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hk.le y0]
  · nlinarith [mul_le_mul_of_nonneg_left y1 hk.le]

theorem second_gap (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ} (ht : 0 ≤ t) :
    max 0 (costate ε t) / 2 ≤ speed ε * ε := by
  have hk := speed_pos hε
  have : costate ε t ≤ 2 * speed ε * ε := by
    unfold costate
    nlinarith [mul_nonneg (sq_nonneg (speed ε)) ht]
  have : max 0 (costate ε t) ≤ 2 * speed ε * ε :=
    max_le (by nlinarith [hε.1]) this
  linarith

/-- S5, two-sided. For `ε ∈ [0, 1/4]` and minimizers `r` for `(1, ε²)`, `r₀` for `(1, 0)`:
almost everywhere on `(0, 1]` the rate gap is at most `ε`; on `(0, t*)` it
is at least `kε - k²t/2`, which tends to `kε ≥ (16/17)ε` as `t → 0`. -/
theorem velocity_gap (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r r₀ : ℝ → Coord}
    (hr : IsMinimizer (1, ε ^ 2) r) (h₀ : IsMinimizer (1, 0) r₀) :
    (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖rate r t - rate r₀ t‖ ≤ ε) ∧
      (∀ t ∈ Ioo 0 (2 * ε / speed ε),
        speed ε * ε - speed ε ^ 2 * t / 2 ≤ ‖rate r t - rate r₀ t‖) ∧
      16 / 17 * ε ≤ speed ε * ε := by
  have hk := speed_pos hε
  have hk1 := speed_le_one hε
  refine ⟨?_, fun t ht => ?_, by nlinarith [speed_ge hε, hε.1]⟩
  · filter_upwards [gap_ae hε hr h₀, ae_restrict_mem measurableSet_Ioc] with t h hm
    rw [h, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have g₁ := first_gap hε (Ioc_subset_Icc_self hm)
    have g₂ := second_gap hε hm.1.le
    have q : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
    refine max_le (g₁.trans q) ?_
    rw [abs_of_nonneg (div_nonneg (le_max_left _ _) zero_le_two)]
    nlinarith [hε.1]
  · have hτ : t < stopTime ε := ht.2
    have tt : t < 1 := hτ.trans (stopTime_lt_one hε)
    have mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, tt⟩
    rw [rate_congr (minimizer_eq hε hr) mem, rate_congr (s := fun u => (u, 0))
      (minimizer_zero_eq h₀) mem, route_rate_left hτ]
    have id : rate (fun u : ℝ => ((u, 0) : Coord)) t = (1, 0) :=
      rate_of_hasDerivAt ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
    rw [id, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [freeVelocity, sub_zero]
    exact (le_abs_self _).trans (le_max_right _ _)

/-- S5. Velocity of the minimizer is not Lipschitz in the endpoint, even almost everywhere:
no constant `C` bounds the rate gap by `C ‖B_ε - B₀‖` for all `ε ∈ [0, 1/4]`. -/
theorem velocity_not_lipschitz :
    ¬ ∃ C : ℝ, ∀ ε ∈ Icc (0 : ℝ) (1 / 4), ∀ r r₀ : ℝ → Coord,
      IsMinimizer (1, ε ^ 2) r → IsMinimizer (1, 0) r₀ →
        ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
          ‖rate r t - rate r₀ t‖ ≤ C * ‖((1 : ℝ), ε ^ 2) - (1, 0)‖ := by
  rintro ⟨C, hC⟩
  set ε : ℝ := 1 / (5 * (|C| + 1)) with hεdef
  have hC1 : 0 < |C| + 1 := by positivity
  have e0 : 0 < ε := by positivity
  have e1 : ε ≤ 1 / 5 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg C]
  have hε : ε ∈ Icc (0 : ℝ) (1 / 4) := ⟨e0.le, by linarith⟩
  have small : |C| * ε < 1 / 5 := by
    rw [hεdef, mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  have hk := speed_pos hε
  have hτ := speed_stopTime hε
  have τ0 : 0 < stopTime ε := by
    rcases (stopTime_nonneg hε).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hτ
      linarith
  have min := (family_minimizer hε).1
  have min₀ : IsMinimizer (1, 0) (route 0) := by simpa using (family_minimizer zero_mem).1
  have bound := hC ε hε _ _ min min₀
  rw [norm_endpoint] at bound
  have sub : Ioo 0 (stopTime ε / 2) ⊆ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, (ht.2.trans (by linarith [stopTime_lt_one hε])).le⟩
  have local_ := ae_restrict_of_ae_restrict_of_subset sub bound
  haveI : (MeasureTheory.ae (volume.restrict (Ioo 0 (stopTime ε / 2)))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; simp [τ0])
  have mem : ∀ᵐ t ∂volume.restrict (Ioo 0 (stopTime ε / 2)), t ∈ Ioo 0 (stopTime ε / 2) :=
    ae_restrict_mem measurableSet_Ioo
  obtain ⟨t, hb, ht⟩ := (local_.and mem).exists
  have lower := (velocity_gap hε min min₀).2.1 t
    ⟨ht.1, ht.2.trans (by unfold stopTime at τ0 ⊢; linarith)⟩
  have hk1 := speed_ge hε
  -- On `(0, t*/2)` the gap is at least `kε/2 ≥ (8/17)ε`, while `C ε² ≤ |C| ε · ε < ε/5`.
  have half : speed ε * ε / 2 ≤ speed ε * ε - speed ε ^ 2 * t / 2 := by
    have : speed ε * t ≤ ε := by nlinarith [ht.2, mul_le_mul_of_nonneg_left ht.2.le hk.le]
    nlinarith [mul_le_mul_of_nonneg_left this hk.le]
  have cb : C * ε ^ 2 ≤ |C| * ε * ε := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)
  nlinarith [mul_lt_mul_of_pos_right small e0]

/-- S6, `L²`. For `ε ∈ [0, 1/4]` and minimizers as in `velocity_gap`, the squared `L²` distance
of the rates has the exact second part `(2k/3)ε³` and lies in `[(2k/3)ε³, (2k/3)ε³ + ε⁴]`. -/
theorem l2_gap (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r r₀ : ℝ → Coord}
    (hr : IsMinimizer (1, ε ^ 2) r) (h₀ : IsMinimizer (1, 0) r₀) :
    ∫ t in (0 : ℝ)..1, ((rate r t).2 - (rate r₀ t).2) ^ 2 = 2 * speed ε * ε ^ 3 / 3 ∧
      2 * speed ε * ε ^ 3 / 3 ≤
        ∫ t in (0 : ℝ)..1, (((rate r t).1 - (rate r₀ t).1) ^ 2 +
          ((rate r t).2 - (rate r₀ t).2) ^ 2) ∧
      ∫ t in (0 : ℝ)..1, (((rate r t).1 - (rate r₀ t).1) ^ 2 +
          ((rate r t).2 - (rate r₀ t).2) ^ 2) ≤ 2 * speed ε * ε ^ 3 / 3 + ε ^ 4 := by
  have gap := gap_ae hε hr h₀
  set f₁ : ℝ → ℝ := fun t => (speed ε * (1 + (route ε t).2) - 1) ^ 2
  set f₂ : ℝ → ℝ := fun t => max 0 (costate ε t) ^ 2 / 4
  have c₁ : ContinuousOn f₁ (uIcc 0 1) :=
    ((continuousOn_const.mul (continuousOn_const.add (route_ac hε).second.continuousOn)).sub
      continuousOn_const).pow 2
  have i₁ : IntervalIntegrable f₁ volume 0 1 := c₁.intervalIntegrable
  have i₂ : IntervalIntegrable f₂ volume 0 1 := (clamp_continuous ε).intervalIntegrable _ _
  have e₂ : ∫ t in (0 : ℝ)..1, ((rate r t).2 - (rate r₀ t).2) ^ 2 = ∫ t in (0 : ℝ)..1, f₂ t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    filter_upwards [gap] with t h
    have := congrArg Prod.snd h
    simp only [Prod.snd_sub] at this
    simp only [f₂, this]
    ring
  have e : ∫ t in (0 : ℝ)..1, (((rate r t).1 - (rate r₀ t).1) ^ 2 +
      ((rate r t).2 - (rate r₀ t).2) ^ 2) = ∫ t in (0 : ℝ)..1, (f₁ t + f₂ t) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    filter_upwards [gap] with t h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    simp only [f₁, f₂, h1, h2]
    ring
  have v₂ : ∫ t in (0 : ℝ)..1, f₂ t = 2 * speed ε * ε ^ 3 / 3 := integral_clamp hε
  have lo : 0 ≤ ∫ t in (0 : ℝ)..1, f₁ t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hi : ∫ t in (0 : ℝ)..1, f₁ t ≤ ε ^ 4 := by
    have := intervalIntegral.integral_mono_on zero_le_one i₁ intervalIntegrable_const
      (fun t ht => (show f₁ t ≤ ε ^ 4 by
        have g := first_gap hε ht
        have : (speed ε * (1 + (route ε t).2) - 1) ^ 2 ≤ (ε ^ 2) ^ 2 :=
          sq_le_sq' (abs_le.1 g).1 (abs_le.1 g).2
        simpa [f₁, ← pow_mul] using this))
    simpa using this
  rw [e₂, e, intervalIntegral.integral_add i₁ i₂, v₂]
  exact ⟨rfl, by linarith, by linarith⟩

/-- S6 in endpoint units, for minimizers as in `velocity_gap`: with `δ = ‖B_ε - B₀‖ = ε²`,
the squared `L²` rate distance lies in
`[(32/51) δ^(3/2), δ^(3/2)]`. -/
theorem l2_exponent (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r r₀ : ℝ → Coord}
    (hr : IsMinimizer (1, ε ^ 2) r) (h₀ : IsMinimizer (1, 0) r₀) :
    32 / 51 * ‖((1 : ℝ), ε ^ 2) - (1, 0)‖ ^ (3 / 2 : ℝ) ≤
        ∫ t in (0 : ℝ)..1, (((rate r t).1 - (rate r₀ t).1) ^ 2 +
          ((rate r t).2 - (rate r₀ t).2) ^ 2) ∧
      ∫ t in (0 : ℝ)..1, (((rate r t).1 - (rate r₀ t).1) ^ 2 +
          ((rate r t).2 - (rate r₀ t).2) ^ 2) ≤ ‖((1 : ℝ), ε ^ 2) - (1, 0)‖ ^ (3 / 2 : ℝ) := by
  have p : ‖((1 : ℝ), ε ^ 2) - (1, 0)‖ ^ (3 / 2 : ℝ) = ε ^ 3 := by
    rw [norm_endpoint, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.1]
    norm_num
  obtain ⟨-, lo, hi⟩ := l2_gap hε hr h₀
  rw [p]
  have hk := speed_ge hε
  have hk1 := speed_le_one hε
  have e3 := pow_nonneg hε.1 3
  constructor
  · nlinarith
  · have : ε ^ 4 ≤ ε ^ 3 / 3 := by nlinarith [hε.2, pow_nonneg hε.1 3]
    nlinarith

/-- S6, position. For minimizers as in `velocity_gap`, at every time of `[0, 1]` they are
within `‖B_ε - B₀‖`, with equality at the
final time: a constant-`1` position bound relative to the minimizer for `(1, 0)`. -/
theorem position_gap (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r r₀ : ℝ → Coord}
    (hr : IsMinimizer (1, ε ^ 2) r) (h₀ : IsMinimizer (1, 0) r₀) :
    (∀ t ∈ Icc (0 : ℝ) 1, ‖r t - r₀ t‖ ≤ ‖((1 : ℝ), ε ^ 2) - (1, 0)‖) ∧
      ‖r 1 - r₀ 1‖ = ‖((1 : ℝ), ε ^ 2) - (1, 0)‖ := by
  refine ⟨fun t ht => ?_, by rw [hr.1.finish, h₀.1.finish]⟩
  rw [minimizer_eq hε hr t ht, minimizer_zero_eq h₀ t ht, norm_endpoint, Prod.mk_sub_mk,
    Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero]
  obtain ⟨y0, y1, x0, x1⟩ := route_bounds hε ht
  exact max_le (abs_le.2 ⟨x0, x1.trans (sq_nonneg ε)⟩) (abs_le.2 ⟨by linarith [sq_nonneg ε], y1⟩)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
