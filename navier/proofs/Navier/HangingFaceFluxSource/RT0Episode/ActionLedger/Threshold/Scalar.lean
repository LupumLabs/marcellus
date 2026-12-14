import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Box
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.FaceFree
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The scalar clamped momentum

Progress coordinates `s = x₁ + x₂`, ordinate `y = x₂`, slope `w = y' ∈ [0, 1]`, length
integrand `F(s, y, w)`. Along a route write `Fy s`, `Fw s` for `F_y`, `F_w` at `(s, y s, w s)`.

* `clamped_momentum`: on `Ioo a b`, `a < b`, for continuous `w ∈ [0, 1]`, continuous bounded
  `Fw` and `|Fy| ≤ B`, from the box premise for `H = Fw - Φ`, `Φ' = Fy`: a `B`-Lipschitz
  `q = Φ + k` with `q' = Fy` and the clamp rule `q ≤ Fw` where `w = 0`, `q = Fw` where `0 < w < 1`,
  `q ≥ Fw` where `w = 1`, with limits at both ends. The comparison and junction-count slices
  take continuous clamped momentum as a hypothesis.
* `clamp_maximizes`, `clamp_unique`: for `F(s, y, ·)` convex on `[0, 1]`, with `F_w` its
  derivative within `[0, 1]` at `w`, the clamp rule implies that `w` maximizes
  `q u - F(s, y, u)` over `[0, 1]`; strictly convex, uniquely (`w = U(s, y, q)`).
* `momentum_eq`, `physical_costate_sub`, `transformed_costate_sub`, `clamp_normal`: the lift
  `P = 2c (F - w q, F + (1 - w) q)` with `c = s' F`, the metric speed when `s' ≥ 0`; `2 G v` is
  `2c (F - w F_w, F + (1 - w) F_w)`; `P - M = 2c (q - F_w)(-w, 1 - w)` physically and
  `2c (q - F_w)(-w, 1)` in `(s, y)`; for `c > 0` the clamp rule gives `Pᵢ ≤ Mᵢ` and
  `vᵢ (Pᵢ - Mᵢ) = 0` at `v = s' (1 - w, w)`, which for `s' ≥ 0` (so that `v` lies in the rate
  cone) says that `P - M` is in the normal cone of the rate cone at `v`.
* `deriv_eq_zero_ae_of_eq`, `clamp_deriv_ae`, `transformed_euler`: at almost every point of a
  level set of `w` where `w` has a derivative `w'`, `w' = 0`; hence `(F_w - q) w' = 0` a.e.
  under the clamp rule, and `(F - w q)' = F_s` where the chain rule holds.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

/-- The continuous clamped momentum on a face-free progress interval. -/
theorem clamped_momentum {a b B C : ℝ} {w Fy Fw Φ : ℝ → ℝ} (hab : a < b)
    (hw : ContinuousOn w (Ioo a b)) (hw01 : ∀ s ∈ Ioo a b, 0 ≤ w s ∧ w s ≤ 1)
    (hFw : ContinuousOn Fw (Ioo a b)) (hFwC : ∀ s ∈ Ioo a b, |Fw s| ≤ C)
    (hFy : ∀ s ∈ Ioo a b, |Fy s| ≤ B) (hΦ : ∀ s ∈ Ioo a b, HasDerivAt Φ (Fy s) s)
    (transfer : ∀ α β, α < β → Icc α β ⊆ Ioo a b → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ s ∈ Icc α β, 0 ≤ z s ∧ z s ≤ 1) → ∫ s in α..β, z s = ∫ s in α..β, w s →
      0 ≤ ∫ s in α..β, (Fw s - Φ s) * (z s - w s)) :
    ∃ q : ℝ → ℝ, (∃ k : ℝ, ∀ s, q s = Φ s + k) ∧ (∀ s ∈ Ioo a b, HasDerivAt q (Fy s) s) ∧
      (∀ s ∈ Ioo a b, w s = 0 → q s ≤ Fw s) ∧
      (∀ s ∈ Ioo a b, 0 < w s → w s < 1 → q s = Fw s) ∧
      (∀ s ∈ Ioo a b, w s = 1 → Fw s ≤ q s) ∧
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, |q s - q t| ≤ B * |s - t|) ∧
      ∃ qa qb : ℝ, Tendsto q (𝓝[>] a) (𝓝 qa) ∧ Tendsto q (𝓝[<] b) (𝓝 qb) := by
  have mid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hFy _ mid)
  have lip : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, |Φ s - Φ t| ≤ B * |s - t| := fun s hs t ht => by
    have := primitive_lipschitz (f := Fy) (fun x hx => by rw [Real.norm_eq_abs]; exact hFy x hx)
      hΦ hs ht
    rwa [Real.norm_eq_abs] at this
  have Φb : ∀ s ∈ Ioo a b, |Φ s - Φ ((a + b) / 2)| ≤ B * (b - a) := fun s hs =>
    (lip s hs _ mid).trans (mul_le_mul_of_nonneg_left (by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) hB)
  have Hb : ∀ s ∈ Ioo a b, |Fw s - Φ s| ≤ C + |Φ ((a + b) / 2)| + B * (b - a) := by
    intro s hs
    have h1 := hFwC s hs
    have h2 := Φb s hs
    have h3 : |Φ s| ≤ |Φ ((a + b) / 2)| + B * (b - a) := by
      have := abs_sub_abs_le_abs_sub (Φ s) (Φ ((a + b) / 2)); linarith
    exact (abs_sub _ _).trans (by linarith)
  have hΦc : ContinuousOn Φ (Ioo a b) := fun s hs => (hΦ s hs).continuousAt.continuousWithinAt
  obtain ⟨k, hk0, hkm, hk1⟩ := box_threshold (H := fun s => Fw s - Φ s) isOpen_Ioo
    ordConnected_Ioo (hFw.sub hΦc) hw hw01
    (fun _ => ⟨-(C + |Φ ((a + b) / 2)| + B * (b - a)), by
      rintro _ ⟨s, hs, rfl⟩; exact (abs_le.mp (Hb s hs)).1⟩)
    (fun _ => ⟨C + |Φ ((a + b) / 2)| + B * (b - a), by
      rintro _ ⟨s, hs, rfl⟩; exact (abs_le.mp (Hb s hs)).2⟩) transfer
  set q : ℝ → ℝ := fun s => Φ s + k
  have qlip : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, |q s - q t| ≤ B * |s - t| := fun s hs t ht => by
    simp only [q, add_sub_add_right_eq_sub]; exact lip s hs t ht
  have L : LipschitzOnWith (Real.toNNReal B) q (Ioo a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B hB]
    exact qlip s hs t ht
  obtain ⟨G, hG, hEq⟩ := L.extend_real
  have lim : ∀ (l : Filter ℝ) (x : ℝ), Ioo a b ∈ l → l ≤ 𝓝 x → Tendsto q l (𝓝 (G x)) :=
    fun l x hl hx => ((hG.continuous.tendsto x).mono_left hx).congr'
      (by filter_upwards [hl] with t ht; exact (hEq ht).symm)
  refine ⟨q, ⟨k, fun _ => rfl⟩, fun s hs => (hΦ s hs).add_const k, fun s hs h0 => ?_,
    fun s hs hp hl => ?_, fun s hs h1 => ?_, qlip, G a, G b,
    lim _ a (Ioo_mem_nhdsGT hab) nhdsWithin_le_nhds,
    lim _ b (Ioo_mem_nhdsLT hab) nhdsWithin_le_nhds⟩
  · have := hk0 s hs h0; simp only [q] at this ⊢; linarith
  · have := hkm s hs hp hl; simp only [q] at this ⊢; linarith
  · have := hk1 s hs h1; simp only [q] at this ⊢; linarith

/-- Tangent line below a convex function on `[0, 1]`, at a point with a derivative within. -/
theorem convex_tangent_le {φ : ℝ → ℝ} {w φ' u : ℝ} (hconv : ConvexOn ℝ (Icc 0 1) φ)
    (hw : w ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hd : HasDerivWithinAt φ φ' (Icc 0 1) w) :
    φ w + φ' * (u - w) ≤ φ u := by
  set g : ℝ → ℝ := fun θ => φ (w + θ * (u - w))
  have maps : MapsTo (fun θ : ℝ => w + θ * (u - w)) (Icc 0 1) (Icc 0 1) := by
    intro θ hθ
    constructor <;> nlinarith [hθ.1, hθ.2, hw.1, hw.2, hu.1, hu.2]
  have hl : HasDerivWithinAt (fun θ : ℝ => w + θ * (u - w)) (u - w) (Icc 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u - w)).const_add w |>.hasDerivWithinAt
  have hd' : HasDerivWithinAt φ φ' (Icc 0 1) (w + 0 * (u - w)) := by simpa using hd
  have hg : HasDerivWithinAt g (φ' * (u - w)) (Icc 0 1) 0 := hd'.comp 0 hl maps
  have slope_le : ∀ θ ∈ Ioc (0 : ℝ) 1, slope g 0 θ ≤ φ u - φ w := by
    intro θ hθ
    have cv := hconv.2 hw hu (by linarith [hθ.2] : (0 : ℝ) ≤ 1 - θ) hθ.1.le (by ring)
    simp only [smul_eq_mul] at cv
    have e : (1 - θ) * w + θ * u = w + θ * (u - w) := by ring
    rw [e] at cv
    rw [slope_def_field, sub_zero]
    have g0 : g 0 = φ w := by simp [g]
    rw [g0, div_le_iff₀ hθ.1]
    simp only [g]
    linarith
  have tend := (hasDerivWithinAt_iff_tendsto_slope.mp hg)
  have e : Icc (0 : ℝ) 1 \ {0} = Ioc 0 1 := by
    ext θ; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hne⟩; exact ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0.le, h1⟩, h0.ne'⟩
  rw [e, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at tend
  have := le_of_tendsto tend (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ using slope_le θ hθ)
  linarith

/-- The clamp rule makes `w` a maximizer of `q u - φ u` over `[0, 1]` for convex `φ`. -/
theorem clamp_maximizes {φ : ℝ → ℝ} {w φ' q : ℝ} (hconv : ConvexOn ℝ (Icc 0 1) φ)
    (hw : w ∈ Icc (0 : ℝ) 1) (hd : HasDerivWithinAt φ φ' (Icc 0 1) w)
    (h0 : w = 0 → q ≤ φ') (hm : 0 < w → w < 1 → q = φ') (h1 : w = 1 → φ' ≤ q) :
    ∀ u ∈ Icc (0 : ℝ) 1, q * u - φ u ≤ q * w - φ w := by
  intro u hu
  have tan := convex_tangent_le hconv hw hu hd
  have sign : (q - φ') * (u - w) ≤ 0 := by
    rcases hw.1.lt_or_eq with hpos | hzero
    · rcases hw.2.lt_or_eq with hlt | hone
      · rw [hm hpos hlt, sub_self, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [h1 hone]) (by linarith [hu.2])
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h0 hzero.symm])
        (by linarith [hu.1])
  nlinarith

/-- With `φ` strictly convex the maximizer is unique: `w = U(q)`. -/
theorem clamp_unique {φ : ℝ → ℝ} {w q : ℝ} (hconv : StrictConvexOn ℝ (Icc 0 1) φ)
    (hw : w ∈ Icc (0 : ℝ) 1) (hmax : ∀ u ∈ Icc (0 : ℝ) 1, q * u - φ u ≤ q * w - φ w) :
    ∀ u ∈ Icc (0 : ℝ) 1, u ≠ w → q * u - φ u < q * w - φ w := by
  intro u hu hne
  have hmid : (u + w) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hu.1, hw.1], by linarith [hu.2, hw.2]⟩
  have sc := hconv.2 hu hw hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at sc
  have e : 1 / 2 * u + 1 / 2 * w = (u + w) / 2 := by ring
  rw [e] at sc
  have := hmax _ hmid
  nlinarith

/-- `F_w` is the slope derivative of the length `F = √(v(w)ᵀ G v(w))`, `v(w) = (1 - w, w)`, at a
slope where the form is positive. -/
theorem length_hasDerivAt {g₁₁ g₁₂ g₂₂ w : ℝ}
    (hpos : 0 < g₁₁ * (1 - w) ^ 2 + 2 * g₁₂ * (1 - w) * w + g₂₂ * w ^ 2) :
    HasDerivAt (fun u => Real.sqrt (g₁₁ * (1 - u) ^ 2 + 2 * g₁₂ * (1 - u) * u + g₂₂ * u ^ 2))
      ((-g₁₁ * (1 - w) + g₁₂ * (1 - 2 * w) + g₂₂ * w) /
        Real.sqrt (g₁₁ * (1 - w) ^ 2 + 2 * g₁₂ * (1 - w) * w + g₂₂ * w ^ 2)) w := by
  have hQ : HasDerivAt (fun u => g₁₁ * (1 - u) ^ 2 + 2 * g₁₂ * (1 - u) * u + g₂₂ * u ^ 2)
      (2 * (-g₁₁ * (1 - w) + g₁₂ * (1 - 2 * w) + g₂₂ * w)) w := by
    have h := ((((hasDerivAt_id' w).const_sub 1).pow 2).const_mul g₁₁).add
      ((((hasDerivAt_id' w).const_sub 1).const_mul (2 * g₁₂)).mul (hasDerivAt_id' w)) |>.add
      (((hasDerivAt_id' w).pow 2).const_mul g₂₂)
    exact h.congr_deriv (by norm_num; ring)
  exact (hQ.sqrt hpos.ne').congr_deriv (mul_div_mul_left _ _ two_ne_zero)

/-- The mechanical momentum `2 G v` at `v = s' (1 - w, w)` in terms of `c = s' F`, for every real
`s'`; for `s' ≥ 0`, `c` is the metric speed `√(vᵀ G v)`. -/
theorem momentum_eq {g₁₁ g₁₂ g₂₂ w sp F Fw : ℝ} (hF : 0 < F)
    (hFF : F ^ 2 = g₁₁ * (1 - w) ^ 2 + 2 * g₁₂ * (1 - w) * w + g₂₂ * w ^ 2)
    (hFw : Fw = (-g₁₁ * (1 - w) + g₁₂ * (1 - 2 * w) + g₂₂ * w) / F) :
    (2 * (g₁₁ * (sp * (1 - w)) + g₁₂ * (sp * w)), 2 * (g₁₂ * (sp * (1 - w)) + g₂₂ * (sp * w))) =
      (2 * (sp * F) * (F - w * Fw), 2 * (sp * F) * (F + (1 - w) * Fw)) := by
  have hFw' : F * Fw = -g₁₁ * (1 - w) + g₁₂ * (1 - 2 * w) + g₂₂ * w := by
    rw [hFw]; field_simp
  refine Prod.ext ?_ ?_
  · simp only
    have : 2 * (sp * F) * (F - w * Fw) = 2 * sp * (F ^ 2 - w * (F * Fw)) := by ring
    rw [this, hFF, hFw']; ring
  · simp only
    have : 2 * (sp * F) * (F + (1 - w) * Fw) = 2 * sp * (F ^ 2 + (1 - w) * (F * Fw)) := by ring
    rw [this, hFF, hFw']; ring

/-- Physical costate minus momentum: `2c (q - F_w)(-w, 1 - w)`. -/
theorem physical_costate_sub (c F Fw q w : ℝ) :
    (2 * c * (F - w * q), 2 * c * (F + (1 - w) * q)) -
        (2 * c * (F - w * Fw), 2 * c * (F + (1 - w) * Fw)) =
      (2 * c * (q - Fw) * -w, 2 * c * (q - Fw) * (1 - w)) := by
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- In progress coordinates: `(P_s, P_y) = 2c (F - w q, q)`, `(M_s, M_y) = 2c (F - w F_w, F_w)`,
`P - M = 2c (q - F_w)(-w, 1)`, and the physical pair is `(P_s, P_s + P_y)`. -/
theorem transformed_costate_sub (c F Fw q w : ℝ) :
    (2 * c * (F - w * q), 2 * c * q) - (2 * c * (F - w * Fw), 2 * c * Fw) =
      (2 * c * (q - Fw) * -w, 2 * c * (q - Fw) * 1) ∧
    (2 * c * (F - w * q), 2 * c * (F - w * q) + 2 * c * q) =
      (2 * c * (F - w * q), 2 * c * (F + (1 - w) * q)) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- The clamp rule gives `Pᵢ ≤ Mᵢ` and `vᵢ (Pᵢ - Mᵢ) = 0` at `v = s' (1 - w, w)`, for every real
`s'`. Only for `s' ≥ 0` does `v` lie in the rate cone; then this says that `P - M` is in the
normal cone of the rate cone at `v`. -/
theorem clamp_normal {c sp F Fw q w : ℝ} (hc : 0 < c) (hw : w ∈ Icc (0 : ℝ) 1)
    (h0 : w = 0 → q ≤ Fw) (hm : 0 < w → w < 1 → q = Fw) (h1 : w = 1 → Fw ≤ q) :
    2 * c * (F - w * q) ≤ 2 * c * (F - w * Fw) ∧
    2 * c * (F + (1 - w) * q) ≤ 2 * c * (F + (1 - w) * Fw) ∧
    sp * (1 - w) * (2 * c * (F - w * q) - 2 * c * (F - w * Fw)) = 0 ∧
    sp * w * (2 * c * (F + (1 - w) * q) - 2 * c * (F + (1 - w) * Fw)) = 0 := by
  rcases hw.1.lt_or_eq with hpos | hzero
  · rcases hw.2.lt_or_eq with hlt | hone
    · have e := hm hpos hlt
      subst e
      refine ⟨le_rfl, le_rfl, by ring, by ring⟩
    · subst hone
      have := h1 rfl
      refine ⟨by nlinarith, by nlinarith, by ring, by ring⟩
  · subst hzero
    have := h0 rfl
    refine ⟨by nlinarith, by nlinarith, by ring, by ring⟩

/-- A derivative vanishes almost everywhere on a level set. -/
theorem deriv_eq_zero_ae_of_eq (w : ℝ → ℝ) (c : ℝ) :
    ∀ᵐ s ∂volume, w s = c → ∀ w' : ℝ, HasDerivAt w w' s → w' = 0 := by
  set S := {s | w s = c}
  have null : volume {s ∈ S | 𝓝[S ∩ Ioi s] s = ⊥} = 0 :=
    countable_setOf_isolated_right_within.measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with s hs hc w' hd
  have hne : (𝓝[S ∩ Ioi s] s).NeBot := ⟨fun h => hs ⟨hc, h⟩⟩
  have tend := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono s (show S ∩ Ioi s ⊆ {s}ᶜ from fun t ht => ne_of_gt ht.2))
  have zero : Tendsto (slope w s) (𝓝[S ∩ Ioi s] s) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, show w t = c from ht.1, hc, sub_self, zero_div]
  exact tendsto_nhds_unique tend zero

/-- L8: `(F_w - q) w' = 0` almost everywhere under the clamp rule. -/
theorem clamp_deriv_ae {a b : ℝ} {w q Fw : ℝ → ℝ} (hw01 : ∀ s ∈ Ioo a b, 0 ≤ w s ∧ w s ≤ 1)
    (hm : ∀ s ∈ Ioo a b, 0 < w s → w s < 1 → q s = Fw s) :
    ∀ᵐ s ∂volume, s ∈ Ioo a b → ∀ w' : ℝ, HasDerivAt w w' s → (Fw s - q s) * w' = 0 := by
  filter_upwards [deriv_eq_zero_ae_of_eq w 0, deriv_eq_zero_ae_of_eq w 1] with s h0 h1 hs w' hd
  rcases (hw01 s hs).1.lt_or_eq with hpos | hzero
  · rcases (hw01 s hs).2.lt_or_eq with hlt | hone
    · rw [hm s hs hpos hlt, sub_self, zero_mul]
    · rw [h1 hone w' hd, mul_zero]
  · rw [h0 hzero.symm w' hd, mul_zero]

/-- The transformed Euler equation for `P_s / 2c = F - w q`: where the route integrand has the
chain-rule derivative `Fs + Fy w + Fw w'`, `q' = Fy` and `(Fw - q) w' = 0`, its derivative
is `Fs`. -/
theorem transformed_euler {Fr q w : ℝ → ℝ} {s Fs Fy Fw w' : ℝ}
    (hF : HasDerivAt Fr (Fs + Fy * w s + Fw * w') s) (hq : HasDerivAt q Fy s)
    (hw : HasDerivAt w w' s) (hcl : (Fw - q s) * w' = 0) :
    HasDerivAt (fun t => Fr t - w t * q t) Fs s := by
  exact (hF.sub (hw.mul hq)).congr_deriv (by linear_combination hcl)

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
