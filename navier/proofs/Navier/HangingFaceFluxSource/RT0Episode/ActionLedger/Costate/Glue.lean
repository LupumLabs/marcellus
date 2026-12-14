import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Geometry

/-! # Lipschitz gluing across a closed set and derivatives on a coincidence set

Gluing (L10): a function equal to a `B`-Lipschitz `M` on a closed set `E` and `B`-Lipschitz on
every closed interval whose interior misses `E` is `B`-Lipschitz. The proof joins two times
through the first and last points of `E` between them; components of the complement are never
enumerated. Each closed interval `[s, t]` with `s < t` whose interior misses `E` lies in the
closure of one component of the complement, and agreement with `M` at the endpoints of a
component that lie in `E` is the equation on `E`; for `s = t` the bound is trivial.

Coincidence (L11): where two functions agree, their derivatives agree at every point of the set
that is not isolated in it, whenever both exist. Isolated points of a set of reals are
countable, so no measurability of the set is needed.
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot)

noncomputable section

/-! ## Gluing (L10) -/

private theorem glue_ordered {E : Set ℝ} (hE : IsClosed E) {a b B : ℝ} {P M : ℝ → ℝ}
    (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |M t - M s| ≤ B * |t - s|)
    (hPM : ∀ t ∈ E ∩ Icc a b, P t = M t)
    (hgap : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u ∈ Ioo s t, u ∉ E) →
      |P t - P s| ≤ B * (t - s))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |P t - P s| ≤ B * (t - s) := by
  by_cases hfree : ∀ u ∈ Ioo s t, u ∉ E
  · exact hgap s t hs.1 hst ht.2 hfree
  push Not at hfree
  obtain ⟨u, hu, huE⟩ := hfree
  set S := E ∩ Icc s t with hSdef
  have hS : IsCompact S := isCompact_Icc.inter_left hE
  have hSne : S.Nonempty := ⟨u, huE, hu.1.le, hu.2.le⟩
  have h1 : sInf S ∈ S := hS.sInf_mem hSne
  have h2 : sSup S ∈ S := hS.sSup_mem hSne
  have h12 : sInf S ≤ sSup S := csInf_le_csSup hSne hS.bddBelow hS.bddAbove
  have mem : ∀ x ∈ S, x ∈ E ∩ Icc a b := fun x hx =>
    ⟨hx.1, hs.1.trans hx.2.1, hx.2.2.trans ht.2⟩
  have gap1 : ∀ y ∈ Ioo s (sInf S), y ∉ E := by
    intro y hy hyE
    have : sInf S ≤ y :=
      csInf_le hS.bddBelow ⟨hyE, hy.1.le, hy.2.le.trans h1.2.2⟩
    exact absurd hy.2 (not_lt.2 this)
  have gap2 : ∀ y ∈ Ioo (sSup S) t, y ∉ E := by
    intro y hy hyE
    have : y ≤ sSup S :=
      le_csSup hS.bddAbove ⟨hyE, h2.2.1.trans hy.1.le, hy.2.le⟩
    exact absurd hy.1 (not_lt.2 this)
  have e1 := hgap s (sInf S) hs.1 h1.2.1 (h1.2.2.trans ht.2) gap1
  have e2 := hgap (sSup S) t (hs.1.trans h2.2.1) h2.2.2 ht.2 gap2
  have e3 := hM (sInf S) (mem _ h1).2 (sSup S) (mem _ h2).2
  rw [hPM _ (mem _ h1)] at e1
  rw [hPM _ (mem _ h2)] at e2
  rw [abs_of_nonneg (sub_nonneg.2 h12)] at e3
  calc |P t - P s| ≤ |P t - M (sSup S)| + |M (sSup S) - M (sInf S)| + |M (sInf S) - P s| := by
        have := abs_sub_le (P t) (M (sSup S)) (P s)
        have := abs_sub_le (M (sSup S)) (M (sInf S)) (P s)
        linarith
    _ ≤ B * (t - sSup S) + B * (sSup S - sInf S) + B * (sInf S - s) := by
        gcongr
    _ = B * (t - s) := by ring

/-- Lipschitz gluing across a closed set: `P = M` on `E`, `M` is `B`-Lipschitz on `[a, b]`, and
`P` is `B`-Lipschitz on each closed interval of `[a, b]` whose interior misses `E`. Then `P` is
`B`-Lipschitz on `[a, b]`. -/
theorem lipschitz_glue {E : Set ℝ} (hE : IsClosed E) {a b B : ℝ} {P M : ℝ → ℝ}
    (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |M t - M s| ≤ B * |t - s|)
    (hPM : ∀ t ∈ E ∩ Icc a b, P t = M t)
    (hgap : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u ∈ Ioo s t, u ∉ E) →
      |P t - P s| ≤ B * (t - s)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |P t - P s| ≤ B * |t - s| := by
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact glue_ordered hE hM hPM hgap hs ht hst
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.2 hts)]
    exact glue_ordered hE hM hPM hgap ht hs hts

/-- The gluing with Euclidean length, through the pairings `e · P`. -/
theorem lipschitz_glue_len {E : Set ℝ} (hE : IsClosed E) {a b B : ℝ} (hB : 0 ≤ B)
    {P M : ℝ → Coord}
    (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, len (M t - M s) ≤ B * |t - s|)
    (hPM : ∀ t ∈ E ∩ Icc a b, P t = M t)
    (hgap : ∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u ∈ Ioo s t, u ∉ E) →
      len (P t - P s) ≤ B * (t - s)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, len (P t - P s) ≤ B * |t - s| := by
  intro s hs t ht
  refine len_le_of_dot (mul_nonneg hB (abs_nonneg _)) fun e => ?_
  have pair : ∀ x y : Coord, |dot e x - dot e y| = |dot e (x - y)| := by
    intro x y; rw [dot_sub_right]
  have key := lipschitz_glue hE (B := len e * B) (P := fun u => dot e (P u))
    (M := fun u => dot e (M u))
    (fun s hs t ht => by
      rw [pair, mul_assoc]
      exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hM s hs t ht) (len_nonneg e)))
    (fun t ht => by simp only [hPM t ht])
    (fun s t h1 h2 h3 hfree => by
      rw [pair, mul_assoc]
      exact (abs_dot_le _ _).trans
        (mul_le_mul_of_nonneg_left (hgap s t h1 h2 h3 hfree) (len_nonneg e)))
    s hs t ht
  rw [pair, mul_assoc] at key
  exact (le_abs_self _).trans key

/-! ## Closure on an interval -/

/-- A closed condition holding on `(0, h)` holds on `[0, h]`. -/
theorem nonpos_of_Ioo {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hg : ContinuousOn g (Icc 0 h))
    (H : ∀ t ∈ Ioo 0 h, g t ≤ 0) : ∀ t ∈ Icc 0 h, g t ≤ 0 := by
  have hcl : IsClosed (Icc 0 h ∩ g ⁻¹' Iic 0) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ioo 0 h ⊆ Icc 0 h ∩ g ⁻¹' Iic 0 := fun t ht => ⟨Ioo_subset_Icc_self ht, H t ht⟩
  intro t ht
  rw [← closure_Ioo hh.ne] at ht
  exact (hcl.closure_subset_iff.2 hsub ht).2

theorem eq_zero_of_Ioo {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hg : ContinuousOn g (Icc 0 h))
    (H : ∀ t ∈ Ioo 0 h, g t = 0) : ∀ t ∈ Icc 0 h, g t = 0 := by
  intro t ht
  have h1 := nonpos_of_Ioo hh hg (fun t ht => (H t ht).le) t ht
  have h2 := nonpos_of_Ioo hh hg.neg (fun t ht => by simp [H t ht]) t ht
  simp only [neg_nonpos] at h2
  linarith

/-- A Lipschitz bound on `(0, h)` for a function continuous on `[0, h]` holds on `[0, h]`. -/
theorem lipschitz_of_Ioo {g : ℝ → ℝ} {h C : ℝ} (hh : 0 < h) (hg : ContinuousOn g (Icc 0 h))
    (H : ∀ s ∈ Ioo 0 h, ∀ t ∈ Ioo 0 h, |g t - g s| ≤ C * |t - s|) :
    ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, |g t - g s| ≤ C * |t - s| := by
  have cont : ∀ y, ContinuousOn (fun x => |g y - g x| - C * |y - x|) (Icc 0 h) := by
    intro y
    have hc : ContinuousOn (fun x : ℝ => g y - g x) (Icc 0 h) := continuousOn_const.sub hg
    exact hc.abs.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id).abs)
  have step : ∀ s ∈ Icc 0 h, ∀ t ∈ Ioo 0 h, |g t - g s| ≤ C * |t - s| := by
    intro s hs t ht
    have := nonpos_of_Ioo hh (cont t) (fun x hx => by
      have := H x hx t ht; linarith) s hs
    linarith
  intro s hs t ht
  have := nonpos_of_Ioo hh (cont s) (fun x hx => by
    have := step s hs x hx
    rw [abs_sub_comm (g s), abs_sub_comm s]; linarith) t ht
  rw [abs_sub_comm (g t), abs_sub_comm t]; linarith

/-! ## Derivatives on a coincidence set (L11) -/

/-- Two functions that agree on a set have equal derivatives almost everywhere on it, wherever
both are differentiable. The set need not be measurable. -/
theorem deriv_eq_of_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : ℝ → V}
    {S : Set ℝ} (hFG : EqOn F G S) :
    ∀ᵐ t, t ∈ S → DifferentiableAt ℝ F t → DifferentiableAt ℝ G t → deriv F t = deriv G t := by
  have hcount := countable_setOf_isolated_right_within (s := S)
  have hnull : ∀ᵐ t, t ∉ {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥} := by
    rw [ae_iff]; simpa using hcount.measure_zero volume
  filter_upwards [hnull] with t hiso htS hF hG
  have hne : (𝓝[S \ {t}] t).NeBot := by
    refine ⟨fun hbot => hiso ⟨htS, ?_⟩⟩
    refine le_bot_iff.1 (hbot ▸ nhdsWithin_mono t fun u hu => ⟨hu.1, ?_⟩)
    exact ne_of_gt hu.2
  have tF := hasDerivWithinAt_iff_tendsto_slope.1 (hF.hasDerivAt.hasDerivWithinAt (s := S))
  have tG := hasDerivWithinAt_iff_tendsto_slope.1 (hG.hasDerivAt.hasDerivWithinAt (s := S))
  refine tendsto_nhds_unique tF (tG.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [slope, vsub_eq_sub, hFG hu.1, hFG htS]

/-- Absolutely continuous version: equal derivatives almost everywhere on the coincidence set
inside the interval. -/
theorem deriv_eq_of_eqOn_ac {F G : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (hG : AbsolutelyContinuousOnInterval G a b)
    (hFG : EqOn F G S) : ∀ᵐ t, t ∈ S ∩ uIcc a b → deriv F t = deriv G t := by
  filter_upwards [deriv_eq_of_eqOn hFG, hF.ae_differentiableAt, hG.ae_differentiableAt]
    with t h hFt hGt ht
  exact h ht.1 (hFt ht.2) (hGt ht.2)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate
