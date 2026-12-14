import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Sufficiency
import Mathlib.Topology.Order.IntermediateValue

/-! # Marks on inner stops: the Rolle step (J7)

* `innerStop_interval`: for a slope `w` continuous on `(a, b)` with values in `[0, 1]`, a
  nontrivial inner stop component is `[c, d] ⊆ (a, b)` with `c < d`, `w` constant `0` or `1` on
  it, and free points accumulating at `c` from the left and at `d` from the right.
* `stop_mark`: on such an interval with stop slope `k ∈ {0, 1}`, a clamped momentum `q` meets
  `F_w(s, ℓ s, k)` at both ends, `ℓ s = y c + k (s - c)` the axis line, because free points
  where `q = F_w(s, y, y')` accumulate there and `F_w` is jointly continuous along the route.
  With `φ(s) = F_w(s, ℓ s, k)` having a derivative `φ'` at every point of `[c, d]`, `φ'` and
  `F_y(·, ℓ ·, k)` continuous there, and `ρ = F_y(s, ℓ s, k) - φ'`, the residual of the axis
  line, `h = q - φ` is absolutely continuous on `[c, d]` with `h' = ρ` almost everywhere, so
  `∫ c..d ρ = 0`, `∫ c..t ρ = h t` has the sign of `h` (`≤ 0` for `k = 0`, `≥ 0` for `k = 1`)
  on `[c, d]`, and `ρ` vanishes in `(c, d)`. This is the Rolle step of the N9 docstring for
  complete stop components.

Not mechanized: singleton stops (the expansion at an isolated touch), and the passage from the
zero of `ρ` to an eligible root of the landed cubic (`JunctionCount.Eligible`): the residual
identity along the axis line, the binary cubic of two cells, the ratio `m₁/m₂` along the line
with numerator `D`, and the parity and orientation of the root. So `hmark` stays a hypothesis.

`boundary_stop_no_mark` refutes the stronger claim that every stop carries a mark: for
`F (x, w) = (w - x₁)²` on `(-1, 1/2)` the route with slope `max s 0` is a graph minimizer with a
clamped momentum, its stop `(-1, 0]` reaches `a = -1`, and the residual of every horizontal axis
line is `2` at every point.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open JunctionCount (slopeDeriv stateDeriv ClampedMomentum innerStops stopSet freeSet components
  stopComponent_clamp free_or_stop)

/-- **J7, topology.** A nontrivial inner stop component of a slope continuous on `(a, b)` with
values in `[0, 1]` is a closed interval `[c, d] ⊆ (a, b)`, `c < d`, with the slope constant `0`
or `1` on it, and free points accumulate at `c` from the left and at `d` from the right. -/
theorem innerStop_interval {a b : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo a b))
    (h01 : ∀ t ∈ Ioo a b, w t ∈ Icc 0 1) {K : Set ℝ} (hK : K ∈ innerStops a b w)
    (hnt : K.Nontrivial) :
    ∃ c d, c < d ∧ K = Icc c d ∧ Icc c d ⊆ Ioo a b ∧
      ((∀ s ∈ K, w s = 0) ∨ (∀ s ∈ K, w s = 1)) ∧
      c ∈ closure (freeSet a b w ∩ Iio c) ∧ d ∈ closure (freeSet a b w ∩ Ioi d) := by
  obtain ⟨⟨x, hx, rfl⟩, ha, hb⟩ := hK
  set S := stopSet a b w
  set K := connectedComponentIn S x with hKdef
  have hKS : K ⊆ S := connectedComponentIn_subset _ _
  have hKI : K ⊆ Ioo a b := hKS.trans fun _ h => h.1
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have bb : BddBelow K := ⟨a, fun t ht => (hKI ht).1.le⟩
  have ba : BddAbove K := ⟨b, fun t ht => (hKI ht).2.le⟩
  set c := sInf K
  set d := sSup K
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  have hcd : c < d := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact (csInf_le bb hu).trans_lt (h.trans_le (le_csSup ba hv))
    · exact (csInf_le bb hv).trans_lt (h.trans_le (le_csSup ba hu))
  have hcK : c ∈ closure K := csInf_mem_closure ⟨x, hxK⟩ bb
  have hdK : d ∈ closure K := csSup_mem_closure ⟨x, hxK⟩ ba
  have hac : a < c := lt_of_le_of_ne (le_csInf ⟨x, hxK⟩ fun t ht => (hKI ht).1.le)
    fun h => ha (h ▸ hcK)
  have hdb : d < b := lt_of_le_of_ne (csSup_le ⟨x, hxK⟩ fun t ht => (hKI ht).2.le)
    fun h => hb (h ▸ hdK)
  -- Closure points inside `(a, b)` are stop points, and lie in `K`.
  have inK : ∀ e ∈ closure K, e ∈ Ioo a b → e ∈ K := by
    intro e he hI
    have hwc : ContinuousWithinAt w K e :=
      ((hw e hI).mono hKI)
    have him := hwc.mem_closure_image he
    have hcl : closure (w '' K) ⊆ ({0, 1} : Set ℝ) := closure_minimal
      (by rintro _ ⟨t, ht, rfl⟩; rcases (hKS ht).2 with h | h <;> simp [h])
      (Set.toFinite _).isClosed
    have heS : e ∈ S := ⟨hI, by simpa using hcl him⟩
    have hpre : IsPreconnected (insert e K) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert e K)
        (insert_subset he subset_closure)
    exact hpre.subset_connectedComponentIn (mem_insert_of_mem e hxK)
      (insert_subset heS hKS) (mem_insert e K)
  have cK : c ∈ K := inK c hcK ⟨hac, hcd.trans hdb⟩
  have dK : d ∈ K := inK d hdK ⟨hac.trans hcd, hdb⟩
  have hKeq : K = Icc c d := by
    ext t
    exact ⟨fun ht => ⟨csInf_le bb ht, le_csSup ba ht⟩, fun ht =>
      (JunctionCount.cc_ordConnected S x).out cK dK ht⟩
  have hcc : ∀ e ∈ K, connectedComponentIn S e = K := fun e he =>
    (connectedComponentIn_eq he).symm
  refine ⟨c, d, hcd, hKeq, hKeq ▸ hKI, stopComponent_clamp hw ⟨x, hx, rfl⟩, ?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hno
    push Not at hno
    set δ := min ε (c - a)
    have hδ : 0 < δ := lt_min hε (sub_pos.2 hac)
    have sub : Ioc (c - δ) c ⊆ S := by
      intro t ht
      have htI : t ∈ Ioo a b :=
        ⟨by linarith [ht.1, min_le_right ε (c - a)], ht.2.trans_lt (hcd.trans hdb)⟩
      rcases free_or_stop h01 htI with hf | hs
      · rcases ht.2.lt_or_eq with hlt | heq
        · have := hno t ⟨hf, hlt⟩
          rw [Real.dist_eq, abs_of_pos (by linarith)] at this
          linarith [ht.1, min_le_left ε (c - a)]
        · exact heq ▸ hKS cK
      · exact hs
    have hIoc : Ioc (c - δ) c ⊆ K := by
      rw [← hcc c cK]
      exact isPreconnected_Ioc.subset_connectedComponentIn ⟨by linarith, le_rfl⟩ sub
    have := csInf_le bb (hIoc ⟨by linarith, by linarith⟩ : c - δ / 2 ∈ K)
    linarith
  · rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hno
    push Not at hno
    set δ := min ε (b - d)
    have hδ : 0 < δ := lt_min hε (sub_pos.2 hdb)
    have sub : Ico d (d + δ) ⊆ S := by
      intro t ht
      have htI : t ∈ Ioo a b :=
        ⟨(hac.trans hcd).trans_le ht.1, by linarith [ht.2, min_le_right ε (b - d)]⟩
      rcases free_or_stop h01 htI with hf | hs
      · rcases ht.1.lt_or_eq with hlt | heq
        · have := hno t ⟨hf, hlt⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)] at this
          linarith [ht.2, min_le_left ε (b - d)]
        · exact heq ▸ hKS dK
      · exact hs
    have hIco : Ico d (d + δ) ⊆ K := by
      rw [← hcc d dK]
      exact isPreconnected_Ico.subset_connectedComponentIn ⟨le_rfl, by linarith⟩ sub
    have := le_csSup ba (hIco ⟨by linarith, by linarith⟩ : d + δ / 2 ∈ K)
    linarith

/-- **J7, the Rolle step.** Let `y` have a clamped momentum on `(a, b)` and continuous slope
there, with `(s, w) ↦ F_w(s, y s, w)` continuous on `(a, b) × [0, 1]`. Let `[c, d] ⊆ (a, b)`,
`c < d`, carry the stop slope `k ∈ {0, 1}`, with free points accumulating at `c` from the left
and at `d` from the right. Along the axis line `ℓ s = y c + k (s - c)` let
`φ s = F_w(s, ℓ s, k)` have a derivative `φ' s` at every `s ∈ [c, d]`, `φ'` and
`s ↦ F_y(s, ℓ s, k)` continuous on `[c, d]`, and put `ρ s = F_y(s, ℓ s, k) - φ' s`. Then
`∫ c..d ρ = 0`, `ρ` vanishes somewhere in `(c, d)`, and for `t ∈ [c, d]`, `∫ c..t ρ ≤ 0` if
`k = 0` and `0 ≤ ∫ c..t ρ` if `k = 1`. -/
theorem stop_mark {F : ℝ × ℝ → ℝ → ℝ} {a b : ℝ} {y : ℝ → ℝ} (hq : ClampedMomentum F a b y)
    (hw : ContinuousOn (deriv y) (Ioo a b))
    (hFw : ContinuousOn (fun p : ℝ × ℝ => slopeDeriv F (p.1, y p.1) p.2) (Ioo a b ×ˢ Icc 0 1))
    {c d k : ℝ} (hk : k = 0 ∨ k = 1) (hcd : c < d) (hsub : Icc c d ⊆ Ioo a b)
    (hstop : ∀ s ∈ Icc c d, deriv y s = k)
    (hc : c ∈ closure (freeSet a b (deriv y) ∩ Iio c))
    (hd : d ∈ closure (freeSet a b (deriv y) ∩ Ioi d)) {φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc c d,
      HasDerivAt (fun t => slopeDeriv F (t, y c + k * (t - c)) k) (φ' s) s)
    (hφc : ContinuousOn φ' (Icc c d))
    (hFy : ContinuousOn (fun s => stateDeriv F (s, y c + k * (s - c)) k) (Icc c d)) :
    (∫ s in c..d, (stateDeriv F (s, y c + k * (s - c)) k - φ' s)) = 0 ∧
    (∃ s ∈ Ioo c d, stateDeriv F (s, y c + k * (s - c)) k - φ' s = 0) ∧
    ∀ t ∈ Icc c d, (k = 0 → ∫ s in c..t, (stateDeriv F (s, y c + k * (s - c)) k - φ' s) ≤ 0) ∧
      (k = 1 → 0 ≤ ∫ s in c..t, (stateDeriv F (s, y c + k * (s - c)) k - φ' s)) := by
  obtain ⟨hreg, q, ⟨Kq, hKq⟩, hqd, hcl⟩ := hq
  set ℓ : ℝ → ℝ := fun s => y c + k * (s - c) with hℓ
  set ρ : ℝ → ℝ := fun s => stateDeriv F (s, ℓ s) k - φ' s with hρ
  set φ : ℝ → ℝ := fun t => slopeDeriv F (t, ℓ t) k with hφdef
  -- `y` is the axis line on `[c, d]`.
  have hyℓ : ∀ s ∈ Icc c d, y s = ℓ s := by
    intro s hs
    have hdiff : ∀ t ∈ Icc c d, HasDerivAt (fun t => y t - ℓ t) 0 t := by
      intro t ht
      have h1 := (hreg t (hsub ht)).1.hasDerivAt
      rw [hstop t ht] at h1
      have h2 : HasDerivAt ℓ k t :=
        ((((hasDerivAt_id' t).sub_const c).const_mul k).const_add (y c)).congr_deriv (mul_one k)
      have h3 := h1.sub h2
      rw [sub_self] at h3
      exact h3
    have hcont : ContinuousOn (fun t => y t - ℓ t) (Icc c d) := fun t ht =>
      (hdiff t ht).continuousAt.continuousWithinAt
    have := constant_of_has_deriv_right_zero (f := fun t => y t - ℓ t) hcont
      (fun t ht => (hdiff t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) s hs
    simp only [ℓ, sub_self, mul_zero, add_zero] at this
    show y s = y c + k * (s - c)
    linarith
  -- Continuity of `q` on `(a, b)`.
  have qc : ContinuousOn q (Ioo a b) := hKq.continuousOn
  -- `q` meets `φ` at both ends.
  have endpoint : ∀ e ∈ Icc c d, ∀ T : Set ℝ, e ∈ closure (freeSet a b (deriv y) ∩ T) →
      q e = φ e := by
    intro e he T hT
    have heI := hsub he
    have hne : (𝓝[freeSet a b (deriv y) ∩ T] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hT
    have sub' : freeSet a b (deriv y) ∩ T ⊆ Ioo a b := fun t ht => ht.1.1
    have lim1 : Tendsto q (𝓝[freeSet a b (deriv y) ∩ T] e) (𝓝 (q e)) :=
      ((qc e heI).mono sub').tendsto
    have hpath : ContinuousWithinAt (fun t => ((t, deriv y t) : ℝ × ℝ))
        (freeSet a b (deriv y) ∩ T) e :=
      (continuousWithinAt_id.prodMk ((hw e heI).mono sub'))
    have mapsTo : MapsTo (fun t => ((t, deriv y t) : ℝ × ℝ)) (freeSet a b (deriv y) ∩ T)
        (Ioo a b ×ˢ Icc 0 1) := fun t ht => ⟨ht.1.1, ht.1.2.1.le, ht.1.2.2.le⟩
    have hmem : ((e, deriv y e) : ℝ × ℝ) ∈ Ioo a b ×ˢ Icc 0 1 :=
      ⟨heI, by rw [hstop e he]; rcases hk with rfl | rfl <;> norm_num⟩
    have lim2 : Tendsto (fun t => slopeDeriv F (t, y t) (deriv y t))
        (𝓝[freeSet a b (deriv y) ∩ T] e) (𝓝 (slopeDeriv F (e, y e) (deriv y e))) :=
      (ContinuousWithinAt.comp (f := fun t => ((t, deriv y t) : ℝ × ℝ)) (x := e)
        (hFw _ hmem) hpath mapsTo).tendsto
    have eq : ∀ᶠ t in 𝓝[freeSet a b (deriv y) ∩ T] e,
        slopeDeriv F (t, y t) (deriv y t) = q t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hcl t ht.1.1).2.2.1 ht.1.2.1 ht.1.2.2
    have := tendsto_nhds_unique lim1 (lim2.congr' eq)
    rw [this, hstop e he, hyℓ e he]
  have hqc : q c = φ c := endpoint c ⟨le_rfl, hcd.le⟩ _ hc
  have hqd' : q d = φ d := endpoint d ⟨hcd.le, le_rfl⟩ _ hd
  -- `h = q - φ` and its sign.
  set h : ℝ → ℝ := fun s => q s - φ s with hh
  have hsign : ∀ s ∈ Icc c d, (k = 0 → h s ≤ 0) ∧ (k = 1 → 0 ≤ h s) := by
    intro s hs
    obtain ⟨-, -, -, c0, c1⟩ := hcl s (hsub hs)
    have e : φ s = slopeDeriv F (s, y s) k := by simp only [φ, hyℓ s hs]
    refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
    · have := c0 (by rw [hstop s hs, hk0])
      rw [← hk0] at this
      simp only [h]
      rw [e]
      linarith
    · have := c1 (by rw [hstop s hs, hk1])
      rw [← hk1] at this
      simp only [h]
      rw [e]
      linarith
  -- FTC for `h` on `[c, t]`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφc
  have φlip : LipschitzOnWith (Real.toNNReal M) φ (Icc c d) := by
    refine (convex_Icc c d).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun s hs => (hφ s hs).hasDerivWithinAt) fun s hs => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hM s hs).trans (le_max_left _ _)
  have ftc : ∀ t ∈ Icc c d, ∫ s in c..t, ρ s = h t := by
    intro t ht
    have sub' : uIcc c t ⊆ Icc c d := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    have acq : AbsolutelyContinuousOnInterval q c t :=
      (hKq.mono (sub'.trans hsub)).absolutelyContinuousOnInterval
    have acφ : AbsolutelyContinuousOnInterval φ c t :=
      (φlip.mono sub').absolutelyContinuousOnInterval
    have ach : AbsolutelyContinuousOnInterval h c t := acq.fun_sub acφ
    have hcz : h c = 0 := by simp only [h, hqc, sub_self]
    have fund := ach.integral_deriv_eq_sub
    rw [hcz, sub_zero] at fund
    rw [← fund]
    refine intervalIntegral.integral_congr_ae ?_
    have hqd' := hqd
    rw [ae_restrict_iff' measurableSet_Ioo] at hqd'
    filter_upwards [hqd'] with s hs hsI
    rw [uIoc_of_le ht.1] at hsI
    have hsI' : s ∈ Icc c d := ⟨hsI.1.le, hsI.2.trans ht.2⟩
    obtain ⟨-, hqs⟩ := hs (hsub hsI')
    rw [hstop s hsI', hyℓ s hsI'] at hqs
    exact ((hqs.sub (hφ s hsI')).deriv).symm
  have hdz : h d = 0 := by simp only [h, hqd', sub_self]
  have total : ∫ s in c..d, ρ s = 0 := by rw [ftc d ⟨hcd.le, le_rfl⟩, hdz]
  refine ⟨total, ?_, fun t ht => ⟨fun hk0 => (ftc t ht).symm ▸ (hsign t ht).1 hk0,
    fun hk1 => (ftc t ht).symm ▸ (hsign t ht).2 hk1⟩⟩
  -- A continuous `ρ` with zero integral vanishes inside.
  have ρc : ContinuousOn ρ (Icc c d) := hFy.sub hφc
  by_contra hno
  push Not at hno
  set m := (c + d) / 2
  have hm : m ∈ Ioo c d := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have same : ∀ s ∈ Ioo c d, 0 < ρ m * ρ s := by
    intro s hs
    by_contra hneg
    push Not at hneg
    have sub' : uIcc m s ⊆ Icc c d := by
      rcases le_total m s with h' | h'
      · rw [uIcc_of_le h']; exact Icc_subset_Icc hm.1.le hs.2.le
      · rw [uIcc_of_ge h']; exact Icc_subset_Icc hs.1.le hm.2.le
    have hlt : ρ m * ρ s < 0 :=
      lt_of_le_of_ne hneg (mul_ne_zero (hno m hm) (hno s hs))
    have hz : (0 : ℝ) ∈ uIcc (ρ m) (ρ s) := by
      rw [mem_uIcc]
      rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2.le, h1.le⟩
      · exact Or.inl ⟨h1.le, h2.le⟩
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (ρc.mono sub') hz
    have huI : u ∈ Ioo c d := by
      rcases le_total m s with h' | h'
      · rw [uIcc_of_le h'] at hu; exact ⟨hm.1.trans_le hu.1, hu.2.trans_lt hs.2⟩
      · rw [uIcc_of_ge h'] at hu; exact ⟨hs.1.trans_le hu.1, hu.2.trans_lt hm.2⟩
    exact hno u huI hu0
  have hint : IntervalIntegrable ρ volume c d := (ρc.intervalIntegrable_of_Icc hcd.le)
  rcases lt_or_gt_of_ne (hno m hm) with hneg | hpos
  · have := intervalIntegral.intervalIntegral_pos_of_pos_on hint.neg
      (fun s hs => by
        have := same s hs
        simp only [Pi.neg_apply]
        nlinarith [neg_pos.2 hneg]) hcd
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, total, neg_zero] at this
    exact lt_irrefl _ this
  · have := intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun s hs => by have := same s hs; nlinarith) hcd
    rw [total] at this
    exact lt_irrefl _ this

/-! ## A stop that reaches an end carries no mark -/

/-- `F (x, w) = (w - x₁)²`. -/
noncomputable def rampF (x : ℝ × ℝ) (w : ℝ) : ℝ := (w - x.1) ^ 2

/-- `y s = ∫ u in 0..s, max u 0`: slope `max s 0`. -/
noncomputable def ramp (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, max u 0

theorem ramp_hasDerivAt (s : ℝ) : HasDerivAt ramp (max s 0) s :=
  ((continuous_id.max continuous_const).integral_hasStrictDerivAt 0 s).hasDerivAt

theorem rampF_slope (x : ℝ × ℝ) (w : ℝ) : HasDerivAt (rampF x) (2 * (w - x.1)) w := by
  have h := ((hasDerivAt_id' w).sub_const x.1).pow 2
  refine h.congr_deriv ?_
  norm_num

theorem rampF_state (s y w : ℝ) : HasDerivAt (fun y' => rampF (s, y') w) 0 y := by
  show HasDerivAt (fun _ => (w - s) ^ 2) 0 y
  exact hasDerivAt_const y _

/-- **J7, refutation of the stronger claim.** For `F (x, w) = (w - x₁)²` and the route `y` with
slope `max s 0` on `(-1, 1/2)`: `y` has a clamped momentum and is graph-minimal in the plane, its
stop set is `(-1, 0]`, a stop component whose closure contains `a = -1`, and along every
horizontal axis line `F_y = 0` while `F_w(·, y₀, 0)` has derivative `-2`, so the residual
`F_y - (F_w)'` is `2` at every point of the stop. -/
theorem boundary_stop_no_mark :
    ClampedMomentum rampF (-1) (1 / 2) ramp ∧ GraphMinimal rampF univ (-1) (1 / 2) ramp ∧
    stopSet (-1) (1 / 2) (deriv ramp) = Ioc (-1) 0 ∧
    Ioc (-1 : ℝ) 0 ∈ components (stopSet (-1) (1 / 2) (deriv ramp)) ∧
    (-1 : ℝ) ∈ closure (Ioc (-1 : ℝ) 0) ∧
    ∀ y₀ s : ℝ, HasDerivAt (fun t => slopeDeriv rampF (t, y₀) 0) (-2) s ∧
      stateDeriv rampF (s, y₀) 0 = 0 := by
  have dy : ∀ s, deriv ramp s = max s 0 := fun s => (ramp_hasDerivAt s).deriv
  have sd : ∀ x w, slopeDeriv rampF x w = 2 * (w - x.1) := fun x w => (rampF_slope x w).deriv
  have std : ∀ s y w, stateDeriv rampF (s, y) w = 0 := fun s y w => (rampF_state s y w).deriv
  have hq : ClampedMomentum rampF (-1) (1 / 2) ramp := by
    refine ⟨fun s hs => ⟨(ramp_hasDerivAt s).differentiableAt, ?_,
      (rampF_slope _ _).differentiableAt, (rampF_slope _ _).differentiableAt,
      (rampF_slope _ _).differentiableAt⟩, fun _ => 0,
      ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩,
      ae_of_all _ fun s => ⟨(rampF_state _ _ _).differentiableAt, ?_⟩, fun s hs => ?_⟩
    · rw [dy]
      exact ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩
    · rw [std]; exact hasDerivAt_const s 0
    · simp only [sd, dy]
      refine ⟨fun h => ?_, fun h => ?_, fun h0 h1 => ?_, fun _ => ?_, fun h => ?_⟩
      · exact max_eq_right (by linarith)
      · linarith [hs.2]
      · rw [max_eq_left (by by_contra h'; rw [max_eq_right (by linarith)] at h0; linarith)]
        ring
      · rcases le_total s 0 with h' | h'
        · nlinarith
        · rw [max_eq_left h'] at *; nlinarith
      · exfalso
        have := le_max_iff.1 h.ge
        rcases le_total s 0 with h' | h'
        · rw [max_eq_right h'] at h; norm_num at h
        · rw [max_eq_left h'] at h; linarith [hs.2]
  have hadm : GraphAdmissible rampF univ (-1) (1 / 2) ramp := by
    refine ⟨⟨Real.toNNReal (1 / 2), ?_⟩, ?_, fun _ _ => trivial, ?_, by norm_num⟩
    · refine (convex_Icc (-1 : ℝ) (1 / 2)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun s _ => (ramp_hasDerivAt s).hasDerivWithinAt) fun s hs => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by norm_num), Real.norm_eq_abs,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le hs.2 (by norm_num)
    · rw [ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ fun s hs => by
        rw [dy]; exact ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩
    · simp only [dy, rampF]
      exact (by fun_prop : Continuous fun s : ℝ => (max s 0 - s) ^ 2).intervalIntegrable _ _
  have hmin : GraphMinimal rampF univ (-1) (1 / 2) ramp := by
    refine graphMinimal_of_clampedMomentum hadm hq (fun s _ => ?_) fun s _ => ?_
    · show DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.2 - s) ^ 2) _
      fun_prop
    · refine ⟨convex_univ.prod (convex_Icc 0 1), fun u _ v _ α β hα hβ hαβ => ?_⟩
      simp only [rampF, smul_eq_mul, Prod.smul_snd, Prod.snd_add]
      have hβ' : β = 1 - α := by linarith
      subst hβ'
      nlinarith [mul_nonneg hα hβ, sq_nonneg (u.2 - v.2)]
  have hS : stopSet (-1) (1 / 2) (deriv ramp) = Ioc (-1) 0 := by
    ext t
    simp only [stopSet, mem_setOf_eq, dy, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h | h⟩
      · exact ⟨h1, max_eq_right_iff.1 h⟩
      · exfalso
        rcases le_total t 0 with h' | h'
        · rw [max_eq_right h'] at h; norm_num at h
        · rw [max_eq_left h'] at h; linarith
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, Or.inl (max_eq_right h2)⟩
  refine ⟨hq, hmin, hS, ⟨0, by rw [hS]; norm_num, ?_⟩, ?_, fun y₀ s => ⟨?_, std _ _ _⟩⟩
  · rw [hS]
    exact isPreconnected_Ioc.connectedComponentIn (by norm_num)
  · rw [closure_Ioc (by norm_num)]
    norm_num
  · have e : (fun t => slopeDeriv rampF (t, y₀) 0) = fun t => 2 * (0 - t) := funext fun t => sd _ _
    rw [e]
    have := ((hasDerivAt_id' s).const_sub 0).const_mul 2
    refine this.congr_deriv ?_
    ring

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
