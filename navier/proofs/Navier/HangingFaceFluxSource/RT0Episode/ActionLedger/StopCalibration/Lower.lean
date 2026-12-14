import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope

/-! # Calibration of forward paths by a slope potential

The metric `G = [[a, b], [b, c]](x₁)` depends on the first coordinate only. If `φ(x) ≤ F(x, u) - su`
for every slope `u ≥ 0`, with `F(x, u) = √(a + 2bu + cu²)`, and `s ≤ √c(x)`, then
`√(vᵀGv) ≥ φ(x₁) v₁ + s v₂` for every forward velocity. The right side is the derivative of
`Φ(x₁) + s x₂` with `Φ' = φ`. Along a forward absolutely continuous path from `(0, 0)` to
`(1, 1)` inside `0 ≤ x₁ ≤ 1` the metric length is therefore at least `∫₀¹ φ + s`, whatever the
parametrization, including vertical pieces. When `∫₀¹ φ + s ≥ 0`, Cauchy and Schwarz in time
turn this into the bound `(∫₀¹ φ + s)²/d` for the action on a slab of duration `d`. For an
elliptic metric with `s² < c` pointwise, the best `φ` is `inf_{u ≥ 0} (F - su)`, attained at
`Slope.slope` by `Slope.Elliptic.cost_le`.
-/

open MeasureTheory Set
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration

open PotentialLower (Coord rate AC)

noncomputable section

/-- `vᵀ G(x₁) v` for `G = [[a, b], [b, c]]` depending on the first coordinate. -/
def form (a b c : ℝ → ℝ) (x v : Coord) : ℝ :=
  a x.1 * v.1 ^ 2 + 2 * b x.1 * v.1 * v.2 + c x.1 * v.2 ^ 2

theorem form_nonneg {a b c : ℝ → ℝ} {x : Coord} (ha : 0 < a x.1)
    (hd : b x.1 ^ 2 < a x.1 * c x.1) (v : Coord) : 0 ≤ form a b c x v := by
  have e : a x.1 * form a b c x v =
      (a x.1 * v.1 + b x.1 * v.2) ^ 2 + (a x.1 * c x.1 - b x.1 ^ 2) * v.2 ^ 2 := by
    unfold form
    ring
  have : 0 ≤ a x.1 * form a b c x v := by
    rw [e]
    nlinarith [sq_nonneg (a x.1 * v.1 + b x.1 * v.2), sq_nonneg v.2]
  exact (mul_nonneg_iff_of_pos_left ha).1 this

/-- The pointwise calibration `√(vᵀGv) ≥ φ(x₁) v₁ + s v₂` for a forward velocity. -/
theorem calibration_pointwise {a b c φ : ℝ → ℝ} {s : ℝ} {x v : Coord}
    (lower : ∀ u, 0 ≤ u → φ x.1 ≤ Real.sqrt (a x.1 + 2 * b x.1 * u + c x.1 * u ^ 2) - s * u)
    (vertical : s ≤ Real.sqrt (c x.1)) (h₁ : 0 ≤ v.1) (h₂ : 0 ≤ v.2) :
    φ x.1 * v.1 + s * v.2 ≤ Real.sqrt (form a b c x v) := by
  rcases h₁.eq_or_lt with h | h
  · have e : form a b c x v = c x.1 * v.2 ^ 2 := by
      simp [form, ← h]
    rw [e, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h₂, ← h]
    nlinarith [mul_le_mul_of_nonneg_right vertical h₂]
  · have hu : 0 ≤ v.2 / v.1 := div_nonneg h₂ h.le
    have e : form a b c x v =
        v.1 ^ 2 * (a x.1 + 2 * b x.1 * (v.2 / v.1) + c x.1 * (v.2 / v.1) ^ 2) := by
      unfold form
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
    have l := lower _ hu
    have q : φ x.1 * v.1 + s * v.2 = v.1 * (φ x.1 + s * (v.2 / v.1)) := by
      field_simp
    rw [q]
    exact mul_le_mul_of_nonneg_left (by linarith) h.le

/-! ## The potential `Φ(x₁)` along a path -/

/-- `φ` frozen outside `[0, 1]`. -/
def frozen (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (max 0 (min 1 x))

theorem frozen_eq {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : frozen φ x = φ x := by
  simp [frozen, min_eq_right hx.2, max_eq_right hx.1]

theorem frozen_continuous {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    Continuous (frozen φ) :=
  hφ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A Lipschitz function of an absolutely continuous function is absolutely continuous. -/
theorem ac_comp_lipschitz {Φ : ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) {f : ℝ → ℝ}
    {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Φ (f t)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  have h := hf.const_mul (K : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun E => ?_) h
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hΦ.dist_le_mul _ _

/-- Along an absolutely continuous `f` from `0` to `1`, the derivative of `Φ ∘ f` with
`Φ' = φ` (frozen outside `[0, 1]`) integrates to `∫₀¹ φ`, and equals `φ(f) f'` almost
everywhere where `f` stays in `[0, 1]`. -/
theorem potential_chain {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : AbsolutelyContinuousOnInterval f t₀ t₁) (h₀ : f t₀ = 0) (h₁ : f t₁ = 1) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume t₀ t₁ ∧ (∫ t in t₀..t₁, g t) = ∫ x in (0 : ℝ)..1, φ x ∧
      ∀ᵐ t, t ∈ uIcc t₀ t₁ → f t ∈ Icc (0 : ℝ) 1 → g t = φ (f t) * deriv f t := by
  have hc := frozen_continuous hφ
  set Φ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, frozen φ y with hΦdef
  have hd (x : ℝ) : HasDerivAt Φ (frozen φ x) x := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have bound (x : ℝ) : ‖frozen φ x‖ ≤ M :=
    hM _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have lip : LipschitzWith M.toNNReal Φ := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (bound x).trans (le_max_left _ _)
  have ac := ac_comp_lipschitz lip hf
  refine ⟨fun t => deriv (fun t => Φ (f t)) t, ac.intervalIntegrable_deriv, ?_, ?_⟩
  · rw [ac.integral_deriv_eq_sub, h₀, h₁]
    simp only [hΦdef, intervalIntegral.integral_same, sub_zero]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact frozen_eq hx
  · filter_upwards [hf.ae_differentiableAt] with t ht hmem hrange
    rw [show (fun t => Φ (f t)) = Φ ∘ f from rfl,
      ((hd (f t)).comp t (ht hmem).hasDerivAt).deriv, frozen_eq hrange]

/-! ## Length and action bounds -/

/-- Calibrated length: along a forward absolutely continuous path from `(0, 0)` to `(1, 1)`
with `0 ≤ x₁ ≤ 1` and integrable metric speed, the metric length is at least `∫₀¹ φ + s`. -/
theorem calibration_length {a b c φ : ℝ → ℝ} {s t₀ t₁ : ℝ} {r : ℝ → Coord} (ht : t₀ ≤ t₁)
    (hφ : ContinuousOn φ (Icc 0 1))
    (lower : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u, 0 ≤ u →
      φ x ≤ Real.sqrt (a x + 2 * b x * u + c x * u ^ 2) - s * u)
    (vertical : ∀ x ∈ Icc (0 : ℝ) 1, s ≤ Real.sqrt (c x))
    (hr : AC r t₀ t₁) (start : r t₀ = (0, 0)) (finish : r t₁ = (1, 1))
    (states : ∀ t ∈ Icc t₀ t₁, (r t).1 ∈ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => Real.sqrt (form a b c (r t) (rate r t))) (Ioc t₀ t₁)) :
    (∫ x in (0 : ℝ)..1, φ x) + s ≤ ∫ t in t₀..t₁, Real.sqrt (form a b c (r t) (rate r t)) := by
  obtain ⟨g, gi, gv, ge⟩ := potential_chain hφ hr.first (by rw [start]) (by rw [finish])
  have d₂ := hr.second.integral_deriv_eq_sub
  have i₂ := hr.second.intervalIntegrable_deriv
  have lhs : (∫ x in (0 : ℝ)..1, φ x) + s =
      ∫ t in t₀..t₁, (g t + s * deriv (fun u => (r u).2) t) := by
    rw [intervalIntegral.integral_add gi (i₂.const_mul s), intervalIntegral.integral_const_mul,
      d₂, gv, start, finish]
    ring
  rw [lhs, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_mono_ae_restrict ((gi.add (i₂.const_mul s)).1) finite ?_
  have ge' := (ae_restrict_iff' measurableSet_Ioc).2 (ge.mono fun t h hmem =>
    h (by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hmem))
  filter_upwards [ge', forward, ae_restrict_mem measurableSet_Ioc] with t hg hf hmem
  have hx := states t (Ioc_subset_Icc_self hmem)
  rw [hg hx]
  exact calibration_pointwise (lower _ hx) (vertical _ hx) hf.1 hf.2

/-- Calibrated action: with an elliptic metric on `0 ≤ x₁ ≤ 1` and integrable action, a forward
path from `(0, 0)` to `(1, 1)` on a slab of duration `t₁ - t₀ > 0` has action at least
`(∫₀¹ φ + s)²/(t₁ - t₀)` when `∫₀¹ φ + s ≥ 0`. -/
theorem calibration_action {a b c φ : ℝ → ℝ} {s t₀ t₁ : ℝ} {r : ℝ → Coord} (ht : t₀ < t₁)
    (hφ : ContinuousOn φ (Icc 0 1))
    (lower : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u, 0 ≤ u →
      φ x ≤ Real.sqrt (a x + 2 * b x * u + c x * u ^ 2) - s * u)
    (vertical : ∀ x ∈ Icc (0 : ℝ) 1, s ≤ Real.sqrt (c x))
    (elliptic : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x ∧ b x ^ 2 < a x * c x)
    (nonneg : 0 ≤ (∫ x in (0 : ℝ)..1, φ x) + s)
    (hr : AC r t₀ t₁) (start : r t₀ = (0, 0)) (finish : r t₁ = (1, 1))
    (states : ∀ t ∈ Icc t₀ t₁, (r t).1 ∈ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => form a b c (r t) (rate r t)) (Ioc t₀ t₁)) :
    ((∫ x in (0 : ℝ)..1, φ x) + s) ^ 2 / (t₁ - t₀) ≤
      ∫ t in t₀..t₁, form a b c (r t) (rate r t) := by
  set L := fun t => form a b c (r t) (rate r t) with hL
  have pos (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : 0 ≤ L t := by
    have hx := states t ht'
    exact form_nonneg (elliptic _ hx).1 (elliptic _ hx).2 _
  have sqrtInt : IntegrableOn (fun t => Real.sqrt (L t)) (Ioc t₀ t₁) := by
    have dom : IntegrableOn (fun t => (1 + L t) / 2) (Ioc t₀ t₁) :=
      ((integrableOn_const measure_Ioc_lt_top.ne).add finite).div_const 2
    refine dom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      finite.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
    have h0 := pos t (Ioc_subset_Icc_self hmem)
    have sq := Real.sq_sqrt h0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [sq_nonneg (Real.sqrt (L t) - 1)]
  have len := calibration_length ht.le hφ lower vertical hr start finish states forward sqrtInt
  set ℓ := (∫ x in (0 : ℝ)..1, φ x) + s
  have hd : 0 < t₁ - t₀ := sub_pos.2 ht
  set k := ℓ / (t₁ - t₀) with hk
  have k0 : 0 ≤ k := div_nonneg nonneg hd.le
  have si := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 sqrtInt
  have li := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 finite
  have mono : ∫ t in t₀..t₁, (2 * k * Real.sqrt (L t) - k ^ 2) ≤ ∫ t in t₀..t₁, L t := by
    refine intervalIntegral.integral_mono_on ht.le ((si.const_mul _).sub intervalIntegrable_const)
      li fun t ht' => ?_
    have sq := Real.sq_sqrt (pos t ht')
    nlinarith [sq_nonneg (Real.sqrt (L t) - k)]
  rw [intervalIntegral.integral_sub (si.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at mono
  have step : ℓ ^ 2 / (t₁ - t₀) ≤ 2 * k * ℓ - k ^ 2 * (t₁ - t₀) := by
    rw [hk]
    field_simp
    nlinarith [sq_nonneg ℓ]
  calc ℓ ^ 2 / (t₁ - t₀) ≤ 2 * k * ℓ - k ^ 2 * (t₁ - t₀) := step
    _ ≤ 2 * k * (∫ t in t₀..t₁, Real.sqrt (L t)) - k ^ 2 * (t₁ - t₀) := by
        nlinarith [mul_le_mul_of_nonneg_left len (by linarith : (0 : ℝ) ≤ 2 * k)]
    _ ≤ ∫ t in t₀..t₁, L t := by linarith [mono]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration
