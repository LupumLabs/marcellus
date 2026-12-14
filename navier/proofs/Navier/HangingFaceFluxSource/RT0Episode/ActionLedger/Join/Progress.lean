import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Velocity
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Bounds
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Progress

/-! # A slab minimizer is a graph over progress (J4)

For a nonconstant slab minimizer under the hypotheses of
`SlabRegularity.Minimizer.velocity_lipschitz`, with `L` its metric length, `h = b - a` and
`Λ` the upper ellipticity constant:

* `progress_rate_ge`: the Lipschitz velocity `v` of R4 is forward on `[a, b]` and its
  progress rate is at least `m₀ = L / (h √Λ) > 0`. Constant energy `f = L²/h²` and
  `f ≤ Λ |v|²` give `|v| ≥ L/(h √Λ)`, and `v₁ + v₂ ≥ |v|` for forward `v`.
* `graph_of_minimizer`: with `σ = r₁ + r₂`, `p = σ a`, `q = σ b`, there is `y` with
  `y (σ t) = r₂ t` on `[a, b]`, every `(s - y s, y s)` with `s ∈ [p, q]` a state of the path,
  `0 ≤ y s' - y s ≤ s' - s` for `p ≤ s ≤ s' ≤ q`, differentiable on `(p, q)` with slope in
  `[0, 1]`, and slope Lipschitz in progress with constant `D / m₀²`,
  `D = (2 + √6) L_G V²/λ` the velocity constant of R4 (`Stability.slope_along_inverse`). So the
  converse hypothesis "the slope is Lipschitz in `s`" holds, with that constant.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open PotentialLower (Coord rate)
open Semantics.MeanOscillation (sqNorm subset_closure_of_ae)
open SlabRegularity (SlabMetric Elliptic Minimizer LipschitzMetric length speed_nonneg
  abs_sub_le_length hasDerivAt_fst' hasDerivAt_snd')
open Stability (slopeOf slope_along_inverse)

noncomputable section

variable {G : SlabMetric} {K : Set Coord} {lam Lam LG : ℝ} {r : ℝ → Coord} {a b : ℝ}

/-- A closed condition on a continuous velocity that holds almost everywhere on `[a, b]` holds
on `[a, b]`. -/
theorem closed_of_ae {P : Set ℝ} (hP : IsClosed P) (hab : a < b)
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ P) : Icc a b ⊆ P :=
  (subset_closure_of_ae hab hae).trans hP.closure_subset

/-- `λ ≤ Λ` when `K` is nonempty. -/
theorem elliptic_lam_le (hG : Elliptic G K lam Lam) {x : Coord} (hx : x ∈ K) : lam ≤ Lam := by
  have := (hG.lower x hx (1, 0)).trans (hG.upper x hx (1, 0))
  simp only [sqNorm] at this
  linarith

/-- **J4, progress rate.** A nonconstant slab minimizer, under the hypotheses of
`velocity_lipschitz`, has a velocity `v` as in R4 that is forward on `[a, b]` with progress
rate `v₁ + v₂` at least `L / ((b - a) √Λ) > 0`, `L` the metric length. -/
theorem progress_rate_ge (hab : a < b) (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) {V : ℝ}
    (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2)
    (hne : r a ≠ r b) :
    0 < length G r a b / ((b - a) * Real.sqrt Lam) ∧
    ∃ v : ℝ → Coord, Continuous v ∧
      (∀ s t, sqNorm (v s - v t) ≤ ((2 + Real.sqrt 6) * LG * V ^ 2 / lam) ^ 2 * (s - t) ^ 2) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt r (v t) (Icc a b) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), rate r t = v t) ∧
      ∀ t ∈ Icc a b, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2 ∧
        length G r a b / ((b - a) * Real.sqrt Lam) ≤ (v t).1 + (v t).2 := by
  have adm := hr.admissible
  obtain ⟨v, vc, vl, vd, ve⟩ := hr.velocity_lipschitz hab hG hK hLip hLG hV hspeed
  have lamLam : lam ≤ Lam := elliptic_lam_le hG (adm.mem a ⟨le_rfl, hab.le⟩)
  have Lampos : 0 < Lam := hG.pos.trans_le lamLam
  set L := length G r a b with hL
  have Lpos : 0 < L := by
    have L0 : 0 ≤ L := intervalIntegral.integral_nonneg hab.le fun t _ => speed_nonneg t
    rcases L0.eq_or_lt with h | h
    · exfalso
      obtain ⟨b₁, b₂⟩ := abs_sub_le_length hG adm le_rfl hab.le le_rfl
      rw [show length G r a b = 0 from h.symm, zero_div, abs_nonpos_iff, sub_eq_zero] at b₁ b₂
      exact hne (Prod.ext b₁.symm b₂.symm)
    · exact h
  have hpos : 0 < b - a := sub_pos.2 hab
  set m₀ := L / ((b - a) * Real.sqrt Lam) with hm₀
  have m₀pos : 0 < m₀ := div_pos Lpos (mul_pos hpos (Real.sqrt_pos.2 Lampos))
  -- Forward on `[a, b]`.
  have aeIcc : ∀ᵐ t ∂volume.restrict (Icc a b),
      (0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2) ∧ rate r t = v t ∧
        G.energy (r t) (rate r t) = L ^ 2 / (b - a) ^ 2 ∧ t ∈ Icc a b := by
    have f := adm.forward
    obtain ⟨-, en⟩ := hr.constant_energy hab hG
    rw [ae_restrict_iff' measurableSet_Ioc] at f en
    rw [ae_restrict_iff' measurableSet_Icc] at ve ⊢
    filter_upwards [f, en, ve, (volume : Measure ℝ).ae_ne a] with t h1 h2 h3 h4 hI
    have hI' : t ∈ Ioc a b := ⟨lt_of_le_of_ne hI.1 (Ne.symm h4), hI.2⟩
    exact ⟨h1 hI', h3 hI, h2 hI', hI⟩
  have fwd₁ : Icc a b ⊆ {t | 0 ≤ (v t).1} :=
    closed_of_ae (isClosed_le continuous_const (continuous_fst.comp vc)) hab
      (by filter_upwards [aeIcc] with t ⟨⟨h1, _⟩, h2, _⟩; rw [← h2]; exact h1)
  have fwd₂ : Icc a b ⊆ {t | 0 ≤ (v t).2} :=
    closed_of_ae (isClosed_le continuous_const (continuous_snd.comp vc)) hab
      (by filter_upwards [aeIcc] with t ⟨⟨_, h1⟩, h2, _⟩; rw [← h2]; exact h1)
  -- Energy from below: `L²/h² ≤ Λ |v|²` on `[a, b]`.
  have low : Icc a b ⊆ {t | L ^ 2 / (b - a) ^ 2 ≤ Lam * sqNorm (v t)} := by
    refine closed_of_ae (isClosed_le continuous_const (continuous_const.mul ?_)) hab ?_
    · simp only [sqNorm]
      exact ((continuous_fst.comp vc).pow 2).add ((continuous_snd.comp vc).pow 2)
    · filter_upwards [aeIcc] with t ⟨_, h2, h3, hI⟩
      have := hG.upper _ (adm.mem t hI) (rate r t)
      rw [h3, h2] at this
      exact this
  refine ⟨m₀pos, v, vc, vl, vd, ve, fun t ht => ⟨fwd₁ ht, fwd₂ ht, ?_⟩⟩
  have h1 : 0 ≤ (v t).1 := fwd₁ ht
  have h2 : 0 ≤ (v t).2 := fwd₂ ht
  have hl : L ^ 2 / (b - a) ^ 2 ≤ Lam * sqNorm (v t) := low ht
  have sq : m₀ ^ 2 ≤ ((v t).1 + (v t).2) ^ 2 := by
    have e : m₀ ^ 2 = L ^ 2 / (b - a) ^ 2 / Lam := by
      rw [hm₀, div_pow, mul_pow, Real.sq_sqrt Lampos.le]
      field_simp
    rw [e, div_le_iff₀ Lampos]
    simp only [sqNorm] at hl
    nlinarith [mul_nonneg h1 h2]
  exact (pow_le_pow_iff_left₀ m₀pos.le (add_nonneg h1 h2) two_ne_zero).1 sq

/-- **J4, graph over progress.** Under the hypotheses of `progress_rate_ge`, with
`σ t = (r t).1 + (r t).2`, `m₀ = L / ((b - a) √Λ)` and `D = (2 + √6) L_G V²/λ`: `σ a < σ b` and
there is `y` with `y (σ t) = (r t).2` for `t ∈ [a, b]`, every state `(s - y s, y s)` with
`s ∈ [σ a, σ b]` on the path, `0 ≤ y s' - y s ≤ s' - s` for `σ a ≤ s ≤ s' ≤ σ b`, `y`
differentiable on `(σ a, σ b)` with slope in `[0, 1]`, and
`|y' s - y' s'| ≤ D / m₀² * |s - s'|` there. -/
theorem graph_of_minimizer (hab : a < b) (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hLip : LipschitzMetric G K LG) (hLG : 0 ≤ LG) (hr : Minimizer G K a b r) {V : ℝ}
    (hV : 0 ≤ V) (hspeed : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ V ^ 2)
    (hne : r a ≠ r b) :
    (r a).1 + (r a).2 < (r b).1 + (r b).2 ∧
    ∃ y : ℝ → ℝ, (∀ t ∈ Icc a b, y ((r t).1 + (r t).2) = (r t).2) ∧
      (∀ s ∈ Icc ((r a).1 + (r a).2) ((r b).1 + (r b).2),
        ∃ t ∈ Icc a b, r t = (s - y s, y s)) ∧
      (∀ s ∈ Icc ((r a).1 + (r a).2) ((r b).1 + (r b).2),
        ∀ s' ∈ Icc ((r a).1 + (r a).2) ((r b).1 + (r b).2), s ≤ s' →
          0 ≤ y s' - y s ∧ y s' - y s ≤ s' - s) ∧
      (∀ s ∈ Ioo ((r a).1 + (r a).2) ((r b).1 + (r b).2),
        DifferentiableAt ℝ y s ∧ deriv y s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Ioo ((r a).1 + (r a).2) ((r b).1 + (r b).2),
        ∀ s' ∈ Ioo ((r a).1 + (r a).2) ((r b).1 + (r b).2),
          |deriv y s - deriv y s'| ≤ (2 + Real.sqrt 6) * LG * V ^ 2 / lam /
            (length G r a b / ((b - a) * Real.sqrt Lam)) ^ 2 * |s - s'| := by
  obtain ⟨m₀pos, v, vc, vl, vd, -, fwd⟩ := progress_rate_ge hab hG hK hLip hLG hr hV hspeed hne
  set m₀ := length G r a b / ((b - a) * Real.sqrt Lam) with hm₀
  set D := (2 + Real.sqrt 6) * LG * V ^ 2 / lam with hD
  have D0 : 0 ≤ D := by have := hG.pos; positivity
  set σ : ℝ → ℝ := fun t => (r t).1 + (r t).2 with hσ
  have dint : ∀ t ∈ Ioo a b, HasDerivAt r (v t) t := fun t ht =>
    (vd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have rc : ContinuousOn r (Icc a b) := fun t ht => (vd t ht).continuousWithinAt
  have rc₁ : ContinuousOn (fun t => (r t).1) (Icc a b) := continuous_fst.comp_continuousOn rc
  have rc₂ : ContinuousOn (fun t => (r t).2) (Icc a b) := continuous_snd.comp_continuousOn rc
  have σc : ContinuousOn σ (Icc a b) := rc₁.add rc₂
  have dσ : ∀ t ∈ Ioo a b, HasDerivAt σ ((v t).1 + (v t).2) t := fun t ht =>
    (hasDerivAt_fst' (dint t ht)).add (hasDerivAt_snd' (dint t ht))
  -- Monotone pieces.
  have mono₁ : MonotoneOn (fun t => (r t).1) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) rc₁ (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hasDerivAt_fst' (dint t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hasDerivAt_fst' (dint t ht)).deriv]
      exact (fwd t (Ioo_subset_Icc_self ht)).1
  have mono₂ : MonotoneOn (fun t => (r t).2) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) rc₂ (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hasDerivAt_snd' (dint t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hasDerivAt_snd' (dint t ht)).deriv]
      exact (fwd t (Ioo_subset_Icc_self ht)).2.1
  have grow : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → m₀ * (y - x) ≤ σ y - σ x := by
    have mono : MonotoneOn (fun t => σ t - m₀ * t) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (σc.sub (continuousOn_const.mul continuousOn_id)) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact ((dσ t ht).sub ((hasDerivAt_id' t).const_mul m₀)).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc] at ht
        have hd : HasDerivAt (fun t => σ t - m₀ * t) ((v t).1 + (v t).2 - m₀ * 1) t :=
          (dσ t ht).sub ((hasDerivAt_id' t).const_mul m₀)
        rw [hd.deriv]
        linarith [(fwd t (Ioo_subset_Icc_self ht)).2.2]
    intro x hx y hy hxy
    have := mono hx hy hxy
    simp only at this
    linarith
  have σmono : StrictMonoOn σ (Icc a b) := fun x hx y hy hxy => by
    have := grow x hx y hy hxy.le
    nlinarith [mul_pos m₀pos (sub_pos.2 hxy)]
  have hpq : σ a < σ b := σmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  -- The inverse of `σ` on `[σ a, σ b]`.
  set τ : ℝ → ℝ := Function.invFunOn σ (Icc a b) with hτ
  have surj : ∀ s ∈ Icc (σ a) (σ b), ∃ t ∈ Icc a b, σ t = s := fun s hs =>
    intermediate_value_Icc hab.le σc hs
  have inv : ∀ s ∈ Icc (σ a) (σ b), τ s ∈ Icc a b ∧ σ (τ s) = s := fun s hs =>
    Function.invFunOn_pos (surj s hs)
  have τσ : ∀ t ∈ Icc a b, τ (σ t) = t := fun t ht => by
    have hs : σ t ∈ Icc (σ a) (σ b) :=
      ⟨σmono.monotoneOn ⟨le_rfl, hab.le⟩ ht ht.1, σmono.monotoneOn ht ⟨hab.le, le_rfl⟩ ht.2⟩
    exact σmono.injOn (inv _ hs).1 ht (inv _ hs).2
  have τmono : ∀ s ∈ Icc (σ a) (σ b), ∀ s' ∈ Icc (σ a) (σ b), s ≤ s' → τ s ≤ τ s' := by
    intro s hs s' hs' hss
    by_contra h
    have := σmono (inv s' hs').1 (inv s hs).1 (not_le.1 h)
    rw [(inv s hs).2, (inv s' hs').2] at this
    linarith
  have τlip : ∀ s ∈ Icc (σ a) (σ b), ∀ s' ∈ Icc (σ a) (σ b), |τ s - τ s'| ≤ |s - s'| / m₀ := by
    intro s hs s' hs'
    have h := Stability.inverse_stability (σ := σ) grow (inv s hs).1 (inv s' hs').1
    rw [(inv s hs).2, (inv s' hs').2, sub_self, abs_zero, add_zero] at h
    rw [le_div_iff₀ m₀pos]
    linarith
  have τc : ContinuousOn τ (Icc (σ a) (σ b)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (1 / m₀))
      fun s hs s' hs' => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have := τlip s hs s' hs'
    rw [div_eq_inv_mul] at this
    simpa [one_div] using this
  set y : ℝ → ℝ := fun s => (r (τ s)).2 with hy
  have τint : ∀ s ∈ Ioo (σ a) (σ b), τ s ∈ Ioo a b := by
    intro s hs
    have h := inv s (Ioo_subset_Icc_self hs)
    refine ⟨lt_of_le_of_ne h.1.1 fun he => ?_, lt_of_le_of_ne h.1.2 fun he => ?_⟩
    · have := h.2; rw [← he] at this; linarith [hs.1]
    · have := h.2; rw [he] at this; linarith [hs.2]
  have dy : ∀ s ∈ Ioo (σ a) (σ b), HasDerivAt y (slopeOf (v (τ s))) s := by
    intro s hs
    have ht := τint s hs
    have hsum : 0 < (v (τ s)).1 + (v (τ s)).2 := m₀pos.trans_le (fwd _ (Ioo_subset_Icc_self ht)).2.2
    have hτd : HasDerivAt τ ((v (τ s)).1 + (v (τ s)).2)⁻¹ s := by
      refine HasDerivAt.of_local_left_inverse
        ((τc s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2))
        (dσ _ ht) hsum.ne' ?_
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with s' hs'
      exact (inv s' hs').2
    have := (hasDerivAt_snd' (dint _ ht)).comp s hτd
    refine this.congr_deriv ?_
    simp only [slopeOf]
    field_simp
  refine ⟨hpq, y, fun t ht => by show (r (τ (σ t))).2 = (r t).2; rw [τσ t ht],
    fun s hs => ⟨τ s, (inv s hs).1, ?_⟩, fun s hs s' hs' hss => ?_,
    fun s hs => ⟨(dy s hs).differentiableAt, ?_⟩, fun s hs s' hs' => ?_⟩
  · have := (inv s hs).2
    simp only [σ] at this
    refine Prod.ext ?_ rfl
    simp only [y]
    linarith
  · have hτ := τmono s hs s' hs' hss
    have d1 := mono₁ (inv s hs).1 (inv s' hs').1 hτ
    have d2 := mono₂ (inv s hs).1 (inv s' hs').1 hτ
    have e := congrArg₂ (· - ·) (inv s' hs').2 (inv s hs).2
    simp only [σ] at e d1 d2
    simp only [y]
    constructor <;> linarith
  · rw [(dy s hs).deriv]
    have f := fwd _ (Ioo_subset_Icc_self (τint s hs))
    have hsum : 0 < (v (τ s)).1 + (v (τ s)).2 := m₀pos.trans_le f.2.2
    simp only [slopeOf]
    exact ⟨div_nonneg f.2.1 hsum.le, (div_le_one hsum).2 (by linarith [f.1])⟩
  · rw [(dy s hs).deriv, (dy s' hs').deriv]
    refine slope_along_inverse m₀pos D0 fwd (fun t _ t' _ => ?_) grow inv s
      (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs')
    have h := vl t t'
    have hb : 0 ≤ D * |t - t'| := mul_nonneg D0 (abs_nonneg _)
    rw [norm_prod_le_iff]
    simp only [sqNorm, Prod.fst_sub, Prod.snd_sub] at h
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    constructor
    · refine abs_le_of_sq_le_sq ?_ hb
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg ((v t).2 - (v t').2)]
    · refine abs_le_of_sq_le_sq ?_ hb
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg ((v t).1 - (v t').1)]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
