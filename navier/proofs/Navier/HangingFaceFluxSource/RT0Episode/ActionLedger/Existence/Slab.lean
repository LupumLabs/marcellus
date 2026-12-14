import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Fatou

/-! # Weak slab minimizers exist

Pointwise limits on `[a, b]`, `a < b`, of admissible paths with actions at most `L`, for `G`
elliptic on a closed `K`, are admissible with action at most `L`: the square-root modulus passes
to the limit and gives absolute continuity, monotone coordinates give forward rates, and the
frozen sums of the limit are limits of frozen sums of the sequence, each at most the action plus
`η L / λ` once the partition is so fine that uniform continuity of the coefficients on a compact
part of `K` gives `|Δg₁₁| + |Δg₁₂| + |Δg₂₂| ≤ η` along every cell; Fatou closes. With Arzelà
and Ascoli this is the direct method: a minimizing sequence has a uniformly convergent
subsequence whose limit minimizes. Pointwise closed constraints `r t ∈ P t` pass to the limit,
so the same proof covers fixed endpoints, time-dependent state sets and interior contacts.
Convexity of `K` is not used.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

variable {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}

theorem elliptic_mono {K' : Set Coord} (hG : Elliptic G K lam Lam) (h : K' ⊆ K) :
    Elliptic G K' lam Lam :=
  ⟨hG.pos, fun x hx => hG.lower x (h hx), fun x hx => hG.upper x (h hx), hG.cont₁₁.mono h,
    hG.cont₁₂.mono h, hG.cont₂₂.mono h⟩

/-- A function nondecreasing on `[a, b]` has nonnegative derivative at interior times. -/
theorem deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} {a b t : ℝ} (hf : MonotoneOn f (Icc a b))
    (ht : t ∈ Ioo a b) : 0 ≤ deriv f t := by
  by_cases hd : DifferentiableAt ℝ f t
  · refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), self_mem_nhdsWithin]
      with y hy hne
    have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ t from hne) with h | h
    · exact div_nonneg_of_nonpos (by linarith [hf hy htI h.le]) (by linarith)
    · exact div_nonneg (by linarith [hf htI hy h.le]) (by linarith)
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- **X2 and X3, the limit is admissible and the action is lower semicontinuous.** Let `G` be
elliptic on a closed `K`, `a < b`, and let admissible paths on `[a, b]` in `K` with actions at
most `L` converge pointwise on `[a, b]` to `r`. Then `r` is admissible on `[a, b]` in `K` and its
action is at most `L`. -/
theorem limit_admissible (hG : Elliptic G K lam Lam) (hK : IsClosed K) {a b : ℝ} (hab : a < b)
    {rs : ℕ → ℝ → Coord} (adm : ∀ n, Admissible G K a b (rs n)) {L : ℝ}
    (bound : ∀ n, G.action (rs n) a b ≤ L) {r : ℝ → Coord}
    (lim : ∀ t ∈ Icc a b, Tendsto (fun n => rs n t) atTop (𝓝 (r t))) :
    Admissible G K a b r ∧ G.action r a b ≤ L := by
  set C := L / lam
  have L0 : 0 ≤ L := (action_nonneg hG (adm 0)).trans (bound 0)
  have hC : 0 ≤ C := div_nonneg L0 hG.pos.le
  have mods := fun n => modulus_of_admissible hG (adm n) (bound n)
  have uI : uIcc a b = Icc a b := uIcc_of_le hab.le
  have m₁ : SqrtModulus (fun t => (r t).1) a b C :=
    SqrtModulus.of_tendsto (fun n => (mods n).1) fun t ht => (lim t (uI ▸ ht)).fst_nhds
  have m₂ : SqrtModulus (fun t => (r t).2) a b C :=
    SqrtModulus.of_tendsto (fun n => (mods n).2) fun t ht => (lim t (uI ▸ ht)).snd_nhds
  have hac : AC r a b := ⟨m₁.ac hC, m₂.ac hC⟩
  have hmem : ∀ t ∈ Icc a b, r t ∈ K := fun t ht =>
    hK.mem_of_tendsto (lim t ht) (Eventually.of_forall fun n => (adm n).mem t ht)
  have mono := monotone_of_tendsto (fun n s hs t ht hst =>
    admissible_monotone (adm n) hs.1 hst ht.2) lim
  have forward : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne b] with t hb ht
    have ht' : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩
    exact ⟨deriv_nonneg_of_monotoneOn (fun s hs u hu hsu => (mono s hs u hu hsu).1) ht',
      deriv_nonneg_of_monotoneOn (fun s hs u hu hsu => (mono s hs u hu hsu).2) ht'⟩
  have frozen : ∀ ε > 0, ∀ᶠ N in atTop, frozenSum G r a b N ≤ L + ε := by
    intro ε hε
    obtain ⟨B, hB⟩ : ∃ B, ∀ n, dist (rs n a) (r a) ≤ B := by
      obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _
        (lim a ⟨le_rfl, hab.le⟩)).subset_closedBall (r a)
      exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
    set S := K ∩ Metric.closedBall (r a) (B + Real.sqrt (C * (b - a)))
    have hS : IsCompact S := (isCompact_closedBall _ _).inter_left hK
    have inS : ∀ n, ∀ t ∈ Icc a b, rs n t ∈ S := by
      intro n t ht
      refine ⟨(adm n).mem t ht, ?_⟩
      rw [Metric.mem_closedBall]
      have d := dist_le_sqrt (mods n).1 (mods n).2 (uI ▸ ht) left_mem_uIcc
      have hd : dist t a ≤ b - a := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      have sq : Real.sqrt (C * dist t a) ≤ Real.sqrt (C * (b - a)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hC)
      calc dist (rs n t) (r a) ≤ dist (rs n t) (rs n a) + dist (rs n a) (r a) :=
            dist_triangle _ _ _
        _ ≤ Real.sqrt (C * (b - a)) + B := add_le_add (d.trans sq) (hB n)
        _ = _ := add_comm _ _
    set η := ε / (C + 1)
    have hη : 0 < η := by positivity
    have uc : ∀ g : Coord → ℝ, ContinuousOn g K → ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S,
        dist x y < δ → |g x - g y| < η / 3 := by
      intro g hg
      obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
        (hS.uniformContinuousOn_of_continuous (hg.mono inter_subset_left)) (η / 3) (by positivity)
      exact ⟨δ, hδ, fun x hx y hy hxy => by simpa only [Real.dist_eq] using h x hx y hy hxy⟩
    obtain ⟨δ₁, hδ₁, u₁⟩ := uc _ hG.cont₁₁
    obtain ⟨δ₂, hδ₂, u₂⟩ := uc _ hG.cont₁₂
    obtain ⟨δ₃, hδ₃, u₃⟩ := uc _ hG.cont₂₂
    set δ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    have hsmall : ∀ᶠ N : ℕ in atTop, Real.sqrt (C * ((b - a) / N)) < δ := by
      have h0 := (tendsto_const_div_atTop_nhds_zero_nat (b - a)).const_mul C
      have : Tendsto (fun N : ℕ => Real.sqrt (C * ((b - a) / N))) atTop (𝓝 0) := by
        have h1 := (Real.continuous_sqrt.tendsto (C * 0)).comp h0
        rw [mul_zero, Real.sqrt_zero] at h1
        exact h1
      exact this.eventually (gt_mem_nhds hδ)
    filter_upwards [hsmall, eventually_gt_atTop 0] with N hN hN0
    have each : ∀ n, frozenSum G (rs n) a b N ≤ L + ε := by
      intro n
      have fs := frozenSum_le hG hab (adm n) hN0 (η := η) fun k hk u hu => by
        have hkmem := node_mem hab.le hk.le
        have hu' : u ∈ Icc a b := ⟨hkmem.1.trans hu.1,
          hu.2.trans (node_mem hab.le (Nat.succ_le_of_lt hk)).2⟩
        have d : dist (rs n (node a b N k)) (rs n u) < δ := by
          refine (dist_le_sqrt (mods n).1 (mods n).2 (uI ▸ hkmem) (uI ▸ hu')).trans_lt ?_
          refine lt_of_le_of_lt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hC)) hN
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
          have := hu.2
          rw [node_succ] at this
          linarith
        have x₁ := inS n _ hkmem
        have x₂ := inS n u hu'
        have e₁ := u₁ _ x₁ _ x₂ (d.trans_le (min_le_left _ _))
        have e₂ := u₂ _ x₁ _ x₂ (d.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have e₃ := u₃ _ x₁ _ x₂ (d.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        simp only [osc]
        linarith
      have isq := integral_rate_sq_le hG (adm n)
      have h₁ : G.action (rs n) a b / lam ≤ C := div_le_div_of_nonneg_right (bound n) hG.pos.le
      have h₂ : η * ∫ t in a..b, sqNorm (rate (rs n) t) ≤ η * C :=
        mul_le_mul_of_nonneg_left (isq.trans h₁) hη.le
      have h₃ : η * C ≤ ε := by
        simp only [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith [bound n]
    have tend : Tendsto (fun n => frozenSum G (rs n) a b N) atTop (𝓝 (frozenSum G r a b N)) := by
      refine tendsto_finsetSum _ fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have n₀ := node_mem hab.le hk'.le
      have n₁ := node_mem hab.le (Nat.succ_le_of_lt hk')
      exact (energy_tendsto hG (hmem _ n₀) (Eventually.of_forall fun n => (adm n).mem _ n₀)
        (lim _ n₀) ((lim _ n₁).sub (lim _ n₀))).div_const _
    exact le_of_tendsto' tend each
  obtain ⟨integ, act⟩ := action_le_of_frozen hG hab hac hmem frozen
  exact ⟨⟨hac, hmem, forward, integ, hab.le⟩, act⟩

/-- **X3, lower semicontinuity.** Let `G` be elliptic on a closed `K`, `a < b`, and let
admissible paths on `[a, b]` in `K` with actions at most `E` converge pointwise on `[a, b]` to
`r`. Then the action of `r` is at most the limit inferior of their actions. -/
theorem action_le_liminf (hG : Elliptic G K lam Lam) (hK : IsClosed K) {a b : ℝ} (hab : a < b)
    {rs : ℕ → ℝ → Coord} (adm : ∀ n, Admissible G K a b (rs n)) {E : ℝ}
    (bound : ∀ n, G.action (rs n) a b ≤ E) {r : ℝ → Coord}
    (lim : ∀ t ∈ Icc a b, Tendsto (fun n => rs n t) atTop (𝓝 (r t))) :
    G.action r a b ≤ liminf (fun n => G.action (rs n) a b) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  have freq := frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop bound) hL
  obtain ⟨ψ, hψ, hlt⟩ := extraction_of_frequently_atTop freq
  exact (limit_admissible hG hK hab (fun n => adm (ψ n)) (fun n => (hlt n).le)
    fun t ht => (lim t ht).comp hψ.tendsto_atTop).2

/-- **The direct method under pointwise closed constraints.** Let `G` be elliptic on a closed
`K`, and let `P t` be closed for every `t`. If some admissible path on `[a, b]` in `K` from `p` to
`q` has `ρ t ∈ P t` for all `t ∈ [a, b]`, one such path has least action among all of them. -/
theorem exists_constrained (hG : Elliptic G K lam Lam) (hK : IsClosed K) {a b : ℝ}
    {p q : Coord} {P : ℝ → Set Coord} (hP : ∀ t, IsClosed (P t))
    (ne : ∃ ρ, Admissible G K a b ρ ∧ ρ a = p ∧ ρ b = q ∧ ∀ t ∈ Icc a b, ρ t ∈ P t) :
    ∃ r, (Admissible G K a b r ∧ r a = p ∧ r b = q ∧ ∀ t ∈ Icc a b, r t ∈ P t) ∧
      ∀ ρ, Admissible G K a b ρ → ρ a = p → ρ b = q → (∀ t ∈ Icc a b, ρ t ∈ P t) →
        G.action r a b ≤ G.action ρ a b := by
  obtain ⟨ρ₀, h₀⟩ := ne
  rcases h₀.1.ordered.lt_or_eq with hab | hab
  swap
  · subst hab
    exact ⟨ρ₀, h₀, fun ρ _ _ _ _ => by simp [SlabMetric.action]⟩
  set 𝒞 := {ρ | Admissible G K a b ρ ∧ ρ a = p ∧ ρ b = q ∧ ∀ t ∈ Icc a b, ρ t ∈ P t}
  set S := (fun ρ => G.action ρ a b) '' 𝒞
  have Sne : S.Nonempty := ⟨_, ρ₀, h₀, rfl⟩
  have Sbdd : BddBelow S := ⟨0, by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact action_nonneg hG hρ.1⟩
  set m := sInf S
  have approx : ∀ n : ℕ, ∃ ρ ∈ 𝒞, G.action ρ a b < m + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨_, ⟨ρ, hρ, rfl⟩, h⟩ :=
      exists_lt_of_csInf_lt Sne (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / (n + 1)))
    exact ⟨ρ, hρ, h⟩
  choose ρs hρs hlt using approx
  have bound : ∀ n, G.action (ρs n) a b ≤ m + 1 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [hlt n]
  obtain ⟨φ, hφ, r, -, unif⟩ := exists_uniform_subseq hG hab.le (fun n => (hρs n).1) bound
    (p := p) (R := 0) fun n => by rw [(hρs n).2.1, dist_self]
  have lim : ∀ t ∈ Icc a b, Tendsto (fun n => ρs (φ n) t) atTop (𝓝 (r t)) :=
    fun t ht => unif.tendsto_at ht
  have tail : ∀ ε > 0, Admissible G K a b r ∧ G.action r a b ≤ m + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine limit_admissible hG hK hab (fun n => (hρs (φ (n + N))).1) (L := m + ε) (fun n => ?_)
      fun t ht => (lim t ht).comp (tendsto_add_atTop_nat N)
    have hle : N ≤ φ (n + N) := (Nat.le_add_left N n).trans (hφ.id_le _)
    have : 1 / ((φ (n + N) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)
    linarith [hlt (φ (n + N))]
  have endpoint : ∀ (t : ℝ) (x : Coord), t ∈ Icc a b → (∀ n, ρs n t = x) → r t = x :=
    fun t x ht hx => tendsto_nhds_unique (lim t ht) (by simp only [hx]; exact tendsto_const_nhds)
  refine ⟨r, ⟨(tail 1 one_pos).1, endpoint a p ⟨le_rfl, hab.le⟩ fun n => (hρs n).2.1,
    endpoint b q ⟨hab.le, le_rfl⟩ fun n => (hρs n).2.2.1, fun t ht => (hP t).mem_of_tendsto
      (lim t ht) (Eventually.of_forall fun n => (hρs (φ n)).2.2.2 t ht)⟩, ?_⟩
  intro ρ h₁ h₂ h₃ h₄
  exact (le_of_forall_pos_le_add fun ε hε => (tail ε hε).2).trans
    (csInf_le Sbdd ⟨ρ, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩)

/-- **X4, existence on a slab.** Let `G` be elliptic on a closed `K`. If some admissible path on
`[a, b]` in `K` runs from `p` to `q`, a slab minimizer on `[a, b]` in `K` from `p` to `q` exists.
Convexity of `K` is not assumed. -/
theorem exists_minimizer (hG : Elliptic G K lam Lam) (hK : IsClosed K) {a b : ℝ} {p q : Coord}
    (ne : ∃ ρ, Admissible G K a b ρ ∧ ρ a = p ∧ ρ b = q) :
    ∃ r, Minimizer G K a b r ∧ r a = p ∧ r b = q := by
  obtain ⟨ρ₀, h₀, ha, hb⟩ := ne
  obtain ⟨r, ⟨adm, ra, rb, -⟩, min⟩ := exists_constrained hG hK (P := fun _ => univ)
    (fun _ => isClosed_univ) ⟨ρ₀, h₀, ha, hb, fun _ _ => mem_univ _⟩
  exact ⟨r, ⟨adm, fun ρ hρ hρa hρb =>
    min ρ hρ (hρa.trans ra) (hρb.trans rb) fun _ _ => mem_univ _⟩, ra, rb⟩

/-- **X4 for convex `K`.** Let `G` be elliptic on a closed convex `K`, `a < b`, and `p, q ∈ K`
with `p ≤ q` coordinatewise. A slab minimizer on `[a, b]` in `K` from `p` to `q` exists. -/
theorem exists_minimizer_convex (hG : Elliptic G K lam Lam) (hK : IsClosed K)
    (hconv : Convex ℝ K) {p q : Coord} (hp : p ∈ K) (hq : q ∈ K) (hpq : p.1 ≤ q.1 ∧ p.2 ≤ q.2)
    {a b : ℝ} (hab : a < b) : ∃ r, Minimizer G K a b r ∧ r a = p ∧ r b = q :=
  exists_minimizer hG hK ⟨_, (chord_admissible hG hconv hp hq hpq hab).1, chord_left p q,
    chord_right p q hab⟩

/-! ## No Lavrentiev gap -/

/-- For `a ≤ b` and `V ≥ 0`, an `f` absolutely continuous on `[a, b]` with `|f'| ≤ V` almost
everywhere on `(a, b]` is `V`-Lipschitz on `[a, b]`. -/
theorem lipschitzOnWith_of_deriv_le {f : ℝ → ℝ} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), |deriv f t| ≤ V) :
    LipschitzOnWith (Real.toNNReal V) f (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal V hV]
  have hsub : uIcc y x ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hy hx
  rw [Real.dist_eq, ← (hf.mono hsub).integral_deriv_eq_sub, Real.dist_eq, abs_sub_comm x y]
  have hd' := (ae_restrict_iff' measurableSet_Ioc).1 hd
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := y) (b := x)
    (f := deriv f) (C := V) (by
      filter_upwards [hd'] with t ht htI
      rw [Real.norm_eq_abs]
      refine ht ?_
      have : uIoc y x ⊆ Ioc a b := by
        rw [uIoc_eq_union]
        rcases le_total y x with h | h
        · rw [Ioc_eq_empty (not_lt.2 h), union_empty]
          exact Ioc_subset_Ioc hy.1 hx.2
        · rw [Ioc_eq_empty (not_lt.2 h), empty_union]
          exact Ioc_subset_Ioc hx.1 hy.2
      exact this htI)
  rwa [Real.norm_eq_abs, abs_sub_comm x y] at this

/-- A slab minimizer, for `G` elliptic on `K` and `a < b`, has both coordinates Lipschitz on
`[a, b]`: its action density is constant almost everywhere. -/
theorem minimizer_lipschitz {r : ℝ → Coord} {a b : ℝ} (hab : a < b)
    (hG : Elliptic G K lam Lam) (hr : Minimizer G K a b r) : ActiveControls.Lipschitz r a b := by
  obtain ⟨-, ae⟩ := hr.constant_energy hab hG
  set c := length G r a b ^ 2 / (b - a) ^ 2
  have hc : 0 ≤ c := by positivity
  set V := Real.sqrt (c / lam)
  have mem := (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all volume
    fun t (ht : t ∈ Ioc a b) => hr.admissible.mem t (Ioc_subset_Icc_self ht))
  have sq : ∀ᵐ t ∂volume.restrict (Ioc a b), sqNorm (rate r t) ≤ c / lam := by
    filter_upwards [ae, mem] with t ht hm
    rw [le_div_iff₀ hG.pos, mul_comm, ← ht]
    exact hG.lower _ hm _
  have b₁ : ∀ᵐ t ∂volume.restrict (Ioc a b), |(rate r t).1| ≤ V := by
    filter_upwards [sq] with t ht
    exact Real.abs_le_sqrt (by simp only [sqNorm] at ht; nlinarith [sq_nonneg (rate r t).2])
  have b₂ : ∀ᵐ t ∂volume.restrict (Ioc a b), |(rate r t).2| ≤ V := by
    filter_upwards [sq] with t ht
    exact Real.abs_le_sqrt (by simp only [sqNorm] at ht; nlinarith [sq_nonneg (rate r t).1])
  exact ⟨Real.toNNReal V,
    lipschitzOnWith_of_deriv_le hab.le (Real.sqrt_nonneg _) hr.admissible.ac.first b₁,
    lipschitzOnWith_of_deriv_le hab.le (Real.sqrt_nonneg _) hr.admissible.ac.second b₂⟩

/-- **X9, no Lavrentiev gap.** Let `G` be elliptic on a closed `K`, `a < b`, and let some
admissible path on `[a, b]` in `K` run from `p` to `q`. A slab minimizer `r` from `p` to `q`
exists, it is Lipschitz on `[a, b]`, and its action is the least action both over admissible
paths from `p` to `q` and over Lipschitz admissible paths from `p` to `q`. -/
theorem no_lavrentiev_gap (hG : Elliptic G K lam Lam) (hK : IsClosed K) {a b : ℝ} (hab : a < b)
    {p q : Coord} (ne : ∃ ρ, Admissible G K a b ρ ∧ ρ a = p ∧ ρ b = q) :
    ∃ r, Minimizer G K a b r ∧ r a = p ∧ r b = q ∧ ActiveControls.Lipschitz r a b ∧
      IsLeast {A | ∃ ρ, Admissible G K a b ρ ∧ ρ a = p ∧ ρ b = q ∧ G.action ρ a b = A}
        (G.action r a b) ∧
      IsLeast {A | ∃ ρ, Admissible G K a b ρ ∧ ActiveControls.Lipschitz ρ a b ∧ ρ a = p ∧
        ρ b = q ∧ G.action ρ a b = A} (G.action r a b) := by
  obtain ⟨r, hr, ra, rb⟩ := exists_minimizer hG hK ne
  have lip := minimizer_lipschitz hab hG hr
  refine ⟨r, hr, ra, rb, lip, ⟨⟨r, hr.admissible, ra, rb, rfl⟩, ?_⟩,
    ⟨⟨r, hr.admissible, lip, ra, rb, rfl⟩, ?_⟩⟩
  · rintro _ ⟨ρ, hρ, hρa, hρb, rfl⟩
    exact hr.minimal ρ hρ (hρa.trans ra.symm) (hρb.trans rb.symm)
  · rintro _ ⟨ρ, hρ, -, hρa, hρb, rfl⟩
    exact hr.minimal ρ hρ (hρa.trans ra.symm) (hρb.trans rb.symm)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
