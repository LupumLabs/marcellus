import Mhd.Frontiers.RankOneKypScalarInverseResiduals

/-! A quantitative scalar inverse under a moving frequency price. -/

namespace Mhd.RankOneKypScalarInverse

open RankOneKypZeroFace RankOneKypCollisionBase RankOneKypLowerCertificates ReducedPoint
open RankOneKypSparseChart RankOneKypTailBounds

noncomputable section

variable {p : ReducedPoint}

theorem price_eq (p : ReducedPoint) :
    p.cost * (1 - 2 * ordinate p - transverse p - 5 / 4 * traceSlack p) =
      3 * (p.ρ * (7 - 5 * p.ρ) / 2) *
        (7 - 4 * ordinate p - 5 / 2 * (p.p3 1 + p.p4 1)) ^ 2 := by
  unfold cost ordinate transverse traceSlack p3 p4
  ring

private theorem price_loss {k e τ l : ℝ} (hk : 5 ≤ k) (hk' : k ≤ 7)
    (he : 0 ≤ e) (he' : e ≤ τ) (ht : τ ≤ 1 / 1000) (hl : 1 - τ ≤ l) (hl' : l ≤ 1) :
    0 ≤ 3 * k ^ 2 - 3 * l * (k - 5 / 2 * e) ^ 2 ∧
    3 * k ^ 2 - 3 * l * (k - 5 / 2 * e) ^ 2 ≤ 252 * τ := by
  have hn : 0 ≤ k - 5 / 2 * e := by linarith only [hk, he', ht]
  have hs := pow_le_pow_left₀ hn (show k - 5 / 2 * e ≤ k by linarith only [he]) 2
  have hu : (k - 5 / 2 * e) ^ 2 ≤ 49 := by
    linarith only [hs, mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ 7 + k by linarith only [hk])]
  constructor
  · linarith only [hs, mul_le_mul_of_nonneg_right hl' (sq_nonneg (k - 5 / 2 * e))]
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (k - 5 / 2 * e)),
      mul_le_mul_of_nonneg_left hu (he.trans he'), mul_le_mul hk' he' he (by norm_num), sq_nonneg e]

/-- The trace correction dominates the loss from the moving endpoint. -/
theorem transverse_price_bound (h : OuterFeasible p) (hC : 224 ≤ p.cost)
    (ht : traceSlack p ≤ 1 / 1000) :
    0 ≤ 1 - 2 * ordinate p - 3 * (7 - 4 * ordinate p) ^ 2 / p.cost - transverse p ∧
    1 - 2 * ordinate p - 3 * (7 - 4 * ordinate p) ^ 2 / p.cost - transverse p ≤
      5 / 4 * traceSlack p := by
  obtain ⟨hτ, htri⟩ := triangle h
  have hu : 0 ≤ transverse p := by unfold transverse; positivity
  have hq : 0 ≤ ordinate p := by unfold ordinate; positivity
  obtain ⟨hl, hl'⟩ := ratio_weight_bound h ht
  obtain ⟨h₁, h₂⟩ := price_loss (k := 7 - 4 * ordinate p) (by linarith only [hu, htri])
    (by linarith only [hq]) (add_nonneg h.diag_one.2.2.1 h.diag_one.2.2.2)
    (entry_bounds h).1 ht hl hl'
  have hc : 0 < p.cost := by linarith only [hC]
  have hd := div_mul_cancel₀ (3 * (7 - 4 * ordinate p) ^ 2) hc.ne'
  constructor <;> apply le_of_mul_le_mul_right _ hc <;>
    linarith only [hd, price_eq p, h₁, h₂, mul_le_mul_of_nonneg_right hC hτ, hτ]

-- v is the transverse square prescribed by the zero-trace price equation.
private theorem price_strip {u v t C τ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hC : 224 ≤ C) (hC' : C ≤ 230) (hτ : τ ≤ 1 / 1000)
    (hv : v = 1 - 2 * t - 3 * (7 - 4 * t) ^ 2 / C)
    (h₁ : 0 ≤ v - u) (h₂ : v - u ≤ 5 / 4 * τ) :
    1 / 3 ≤ u + 2 * t ∧ v + 5 / 4 * t ≤ 3 / 8 ∧ t ≤ 3 / 10 := by
  have hc : 0 < C := by linarith only [hC]
  have he : C * (1 - 2 * t - v) = 3 * (7 - 4 * t) ^ 2 := by
    rw [hv]
    linear_combination div_mul_cancel₀ (3 * (7 - 4 * t) ^ 2) hc.ne'
  have hn : 0 ≤ 1 - 2 * t - v :=
    nonneg_of_mul_nonneg_right (he.symm ▸ (by positivity : (0 : ℝ) ≤ 3 * (7 - 4 * t) ^ 2)) hc
  have hk : 3 * (7 - 4 * t) ^ 2 ≤ 147 := by
    have h : t ≤ 1 / 2 := by linarith only [hn, hu, h₁]
    linarith only [mul_le_mul_of_nonneg_left h ht, ht]
  have hv' : v + 5 / 4 * t ≤ 3 / 8 := by
    linarith only [he, mul_le_mul_of_nonneg_right hC' hn, sq_nonneg t, ht]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hC hn, he, hk, h₂, hτ],
    hv', by linarith only [hu, h₁, hv']⟩

private theorem mixed_strip {u t S τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hl : 1 / 3 ≤ u + 2 * t) (hh : u + 5 / 4 * t ≤ 3 / 8)
    (ht' : t ≤ 3 / 10) (hτ : τ ≤ 1 / 1000)
    (hlo : 0 ≤ S - baseline u t) (hhi : S - baseline u t ≤ 16 * τ) :
    u * t ≤ 1 / 16 ∧ |S| ≤ 5 ∧ S ≤ 1 ∧ -7 ≤ S + baseline u t - u * (12 * t - 7) := by
  have hu' : u ≤ 3 / 8 := by linarith only [ht, hh]
  have hp : u * t ≤ 1 / 16 := by
    have ha : u + t ≤ 3 / 8 := by linarith only [hh, ht]
    linarith only [mul_le_mul_of_nonneg_left ha (add_nonneg hu ht), ha, sq_nonneg (u - t)]
  unfold baseline at *
  have hs : S ≤ 1 := by linarith only [hh, ht', hp, hhi, hτ]
  refine ⟨hp, abs_le.mpr ⟨?_, by linarith only [hs]⟩, hs, ?_⟩
  · linarith only [hlo, hl, ht, mul_nonneg hu ht]
  · linarith only [hlo, hl, ht, mul_le_mul_of_nonneg_right hu' ht]

private theorem curve_lower (h : OuterFeasible p) (hτ : traceSlack p ≤ 1 / 1000)
    (hl : 1 / 3 ≤ transverse p + 2 * ordinate p)
    (hh : transverse p + 5 / 4 * ordinate p ≤ 3 / 8) (ht' : ordinate p ≤ 3 / 10) :
    -(125 * traceSlack p) ≤ curve (transverse p) (ordinate p) := by
  have hu : 0 ≤ transverse p := by unfold transverse; positivity
  have ht : 0 ≤ ordinate p := by unfold ordinate; positivity
  obtain ⟨_, h₂, h₃, h₄⟩ := h.diag_one
  obtain ⟨he, hj, _, h₂₃⟩ := entry_bounds h
  obtain ⟨hlo, hhi⟩ := mixed_bound h
  obtain ⟨hp, hs, hs', hx⟩ := mixed_strip hu ht hl hh ht' hτ hlo hhi
  have hwy : |75 * p.w * p.y / 16| ≤ 1 / 4 := by
    unfold transverse ordinate at hh
    rw [abs_le]
    constructor <;> linarith only [hh, sq_nonneg (p.w + p.y), sq_nonneg (p.w - p.y), sq_nonneg p.y]
  have hres := (abs_le.mp (product_bound (product_bound hs hwy) h₂₃)).2
  have huS : transverse p * mixed p ≤ 3 / 8 := by
    linarith only [mul_le_mul_of_nonneg_left hs' hu, hh, ht]
  have hk : transverse p * ordinate p * (7 - 4 * ordinate p) ≤ 7 / 16 := by
    linarith only [hp, mul_nonneg (mul_nonneg hu ht) ht]
  have hpos : 0 ≤ 5 * transverse p * ordinate p * (p.p3 1 + p.p4 1) *
      (5 + 4 * transverse p + 5 * p.p2 1) := by positivity
  rw [curve_residual]
  linarith only [mul_le_mul_of_nonneg_left hx hlo, hhi, hres, hpos, he, h₃,
    mul_le_mul_of_nonneg_right huS h₄, mul_le_mul_of_nonneg_right hk h₂, hj, (triangle h).1]

-- The curve is increasing between the two transverse squares in the price strip.
private theorem curve_mono {u v t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3 / 10) (hu : 0 ≤ u)
    (huv : 0 ≤ v - u) (hv : v + 5 / 4 * t ≤ 3 / 8) : curve u t ≤ curve v t := by
  have h : 0 ≤ (56 * t - 98) * (u + v) + 56 * t ^ 2 - 462 * t + 147 := by
    have ha : 0 ≤ u + v := by linarith only [huv, hu]
    linarith only [ht', hv, huv, mul_nonneg ht ha, sq_nonneg t]
  unfold curve
  linarith only [mul_nonneg huv h]

private theorem quartic_upper {C t v τ : ℝ} (ht : t ≤ 3 / 10) (hC : 224 ≤ C)
    (hC' : C ≤ 230) (hτ : 0 ≤ τ) (hv : v = 1 - 2 * t - 3 * (7 - 4 * t) ^ 2 / C)
    (hf : -(125 * τ) ≤ curve v t) : quartic C t ≤ 32256 * 36 * τ := by
  have hc : 0 < C := by linarith only [hC]
  have hid := quartic_identity (C := C) (t := t) (u := v) (by
    rw [hv]
    linear_combination div_mul_cancel₀ (3 * (7 - 4 * t) ^ 2) hc.ne')
  apply le_of_mul_le_mul_left _ (show 0 < 7 - 4 * t by linarith only [ht])
  linarith only [hid, mul_le_mul_of_nonneg_left hf (sq_nonneg C),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hC' 2) hτ,
    mul_le_mul_of_nonneg_right ht hτ, hτ]

/-- Sign-free ordinate estimate allowing a price excess and a moving ratio. -/
theorem ordinate_price_bound (r : Root) {p : ReducedPoint} (h : OuterFeasible p)
    (hc : r.point.cost ≤ p.cost) (hc' : p.cost ≤ 230) (ht : traceSlack p ≤ 1 / 1000) :
    (ordinate p - r.q) ^ 2 ≤ traceSlack p + (p.cost - r.point.cost) / 1000 := by
  let v := 1 - 2 * ordinate p - 3 * (7 - 4 * ordinate p) ^ 2 / p.cost
  have hC : 224 ≤ p.cost := by linarith only [r.cost_bounds.1, hc]
  have hu : 0 ≤ transverse p := by unfold transverse; positivity
  have hq : 0 ≤ ordinate p := by unfold ordinate; positivity
  obtain ⟨ha, hb⟩ := transverse_price_bound h hC ht
  obtain ⟨hl, hv, hq'⟩ := price_strip (v := v) hq hu hC hc' ht rfl ha hb
  have hh : transverse p + 5 / 4 * ordinate p ≤ 3 / 8 := by linarith only [ha, hv]
  have hf := (curve_lower h ht hl hh hq').trans (curve_mono hq hq' hu ha hv)
  have hQ := quartic_upper hq' hC hc' (triangle h).1 rfl hf
  have hP := quartic_price hq hq' (by linarith only [r.cost_bounds.1]) hc hc'
  linarith only [quartic_growth r hq, hP, hQ, hc]

/-- At the exact price the squared ordinate error is bounded by the trace. -/
theorem ordinate_bound (r : Root) {p : ReducedPoint} (h : OuterFeasible p)
    (hc : p.cost = r.point.cost) (ht : traceSlack p ≤ 1 / 1000) :
    (ordinate p - r.q) ^ 2 ≤ traceSlack p := by
  have hu : p.cost ≤ 230 := by linarith only [hc, r.cost_bounds.2]
  simpa only [hc, sub_self, zero_div, add_zero] using ordinate_price_bound r h hc.ge hu ht

end
end Mhd.RankOneKypScalarInverse
