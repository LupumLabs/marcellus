import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Frozen
import Mathlib.MeasureTheory.Function.Floor

/-! # Fatou for frozen energies of difference quotients

The frozen sum is the integral of the step function equal to `Q_{x_k}(Δₖ / h)` on the cell
`[t_k, t_{k+1})`, with `x_k` the state at the node `t_k`: the energy of the difference quotient of
the cell, the metric frozen at the left node. Where both coordinates of `r` are differentiable,
difference quotients over cells straddling `t` converge to `r'(t)` and the left nodes converge
to `t`, so the step functions converge to `f(r, r')` almost everywhere on `(a, b]`. Fatou's lemma
bounds the extended nonnegative integral of the action density by the limit inferior of the
frozen sums; if the frozen sums are eventually at most `L + ε` for every `ε > 0`, the density is
integrable and the action is at most `L`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity

noncomputable section

/-- For `a < b`, `N > 0` and `t ∈ [a, b)`, the index of the cell of the uniform partition of
`[a, b]` into `N` cells containing `t` (`cellIndex_spec`). At `t = b` it is `N`. -/
def cellIndex (a b : ℝ) (N : ℕ) (t : ℝ) : ℕ := ⌊(t - a) / ((b - a) / N)⌋₊

/-- Frozen value on the cell `k`: `Q_{x_k}(Δₖ / h)`. -/
def cellValue (G : SlabMetric) (r : ℝ → Coord) (a b : ℝ) (N k : ℕ) : ℝ :=
  G.energy (r (node a b N k)) (((b - a) / N)⁻¹ • (r (node a b N (k + 1)) - r (node a b N k)))

/-- For `a < b`, `N > 0` and `t ∈ [a, b)`, the energy of the difference quotient of the cell
containing `t`, with the metric frozen at the left node of that cell. At `t = b` it samples `r`
at `b + (b - a)/N`, outside the slab; the point `b` is null for the integrals here. -/
def frozenStep (G : SlabMetric) (r : ℝ → Coord) (a b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  cellValue G r a b N (cellIndex a b N t)

section Cells

variable {a b : ℝ} {N : ℕ}

theorem cellIndex_spec (hab : a < b) (hN : 0 < N) {t : ℝ} (ht : t ∈ Ico a b) :
    cellIndex a b N t < N ∧ node a b N (cellIndex a b N t) ≤ t ∧
      t < node a b N (cellIndex a b N t + 1) := by
  set h := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  set x := (t - a) / h
  have hx0 : 0 ≤ x := div_nonneg (by linarith [ht.1]) hh.le
  have hxh : x * h = t - a := div_mul_cancel₀ _ hh.ne'
  have hxN : x < N := by
    rw [div_lt_iff₀ hh]
    simp only [h]
    rw [mul_div_cancel₀ _ (Nat.cast_pos.2 hN).ne']
    linarith [ht.2]
  have fl := Nat.floor_le hx0
  have lt := Nat.lt_floor_add_one x
  refine ⟨Nat.cast_lt.1 (fl.trans_lt hxN), ?_, ?_⟩
  · change a + (⌊x⌋₊ : ℝ) * h ≤ t
    nlinarith [mul_le_mul_of_nonneg_right fl hh.le]
  · change t < a + ((⌊x⌋₊ + 1 : ℕ) : ℝ) * h
    push_cast
    nlinarith [mul_lt_mul_of_pos_right lt hh]

theorem cellIndex_eq (hab : a < b) (hN : 0 < N) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (node a b N k) (node a b N (k + 1))) : cellIndex a b N t = k := by
  set h := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  have h1 : (k : ℝ) * h ≤ t - a := by
    have := ht.1
    simp only [node] at this
    linarith
  have h2 : t - a < ((k : ℝ) + 1) * h := by
    have := ht.2
    simp only [node] at this
    push_cast at this
    linarith
  have hx0 : 0 ≤ (t - a) / h := div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans h1) hh.le
  rw [cellIndex, Nat.floor_eq_iff hx0, le_div_iff₀ hh, div_lt_iff₀ hh]
  exact ⟨h1, h2⟩

end Cells

/-- For `G` elliptic on `K`, `a < b`, states in `K` on `[a, b]` and `N ≥ 1`, the frozen sum is
the integral of the step function over `(a, b]`. -/
theorem lintegral_frozenStep {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Icc a b, r t ∈ K) {N : ℕ} (hN : 0 < N) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (frozenStep G r a b N t) =
      ENNReal.ofReal (frozenSum G r a b N) := by
  set h := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  have U : Ico a b = ⋃ k ∈ Finset.range N, Ico (node a b N k) (node a b N (k + 1)) := by
    ext t
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro ht
      obtain ⟨h₁, h₂, h₃⟩ := cellIndex_spec hab hN ht
      exact ⟨_, h₁, h₂, h₃⟩
    · rintro ⟨k, hk, h₁, h₂⟩
      exact ⟨(node_mem hab.le hk.le).1.trans h₁,
        h₂.trans_le (node_mem hab.le (Nat.succ_le_of_lt hk)).2⟩
  have disj : Set.PairwiseDisjoint (↑(Finset.range N))
      (fun k => Ico (node a b N k) (node a b N (k + 1))) := by
    have := (node_mono (N := N) hab.le).pairwise_disjoint_on_Ico_succ
    intro i _ j _ hij
    simpa only [Order.succ_eq_add_one] using this hij
  have nn : ∀ k ∈ Finset.range N, 0 ≤
      G.energy (r (node a b N k)) (r (node a b N (k + 1)) - r (node a b N k)) / h :=
    fun k hk => div_nonneg (hG.energy_nonneg (hmem _ (node_mem hab.le
      (Finset.mem_range.1 hk).le)) _) hh.le
  rw [← setLIntegral_congr Ico_ae_eq_Ioc, U,
    lintegral_biUnion_finset disj fun k _ => measurableSet_Ico, frozenSum,
    ENNReal.ofReal_sum_of_nonneg nn]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hlen : node a b N (k + 1) - node a b N k = h := by
    rw [node_succ]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ico
      (g := fun _ => ENNReal.ofReal (cellValue G r a b N k))
    fun t ht => by simp only [frozenStep, cellIndex_eq hab hN ht], setLIntegral_const,
    Real.volume_Ico, hlen, cellValue,
    ← ENNReal.ofReal_mul (hG.energy_nonneg (hmem _ (node_mem hab.le hk.le)) _),
    SlabMetric.energy_smul]
  congr 1
  have hne : h ≠ 0 := hh.ne'
  change h⁻¹ ^ 2 * _ * h = _ / h
  field_simp

/-- **Straddle.** Difference quotients over intervals `[uₙ, wₙ] ∋ t` shrinking to `t` converge
to the derivative at `t`. -/
theorem slope_tendsto {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) {us ws : ℕ → ℝ}
    (hu : ∀ n, us n ≤ t) (hw : ∀ n, t ≤ ws n) (hlt : ∀ n, us n < ws n)
    (hlen : Tendsto (fun n => ws n - us n) atTop (𝓝 0)) :
    Tendsto (fun n => (f (ws n) - f (us n)) / (ws n - us n)) atTop (𝓝 d) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have lo := (hasDerivAt_iff_isLittleO.1 hf).def (half_pos hε)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 lo
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlen δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hl := hN n hn
  have hpos : 0 < ws n - us n := sub_pos.2 (hlt n)
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hl
  have cw : dist (ws n) t < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hw n))]
    linarith [hu n]
  have cu : dist (us n) t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hu n))]
    linarith [hw n]
  have ew := hδb cw
  have eu := hδb cu
  simp only [smul_eq_mul, Real.norm_eq_abs] at ew eu
  rw [abs_of_nonneg (sub_nonneg.2 (hw n))] at ew
  rw [abs_of_nonpos (sub_nonpos.2 (hu n))] at eu
  have key : |f (ws n) - f (us n) - (ws n - us n) * d| ≤ ε / 2 * (ws n - us n) := by
    have e : f (ws n) - f (us n) - (ws n - us n) * d =
        (f (ws n) - f t - (ws n - t) * d) - (f (us n) - f t - (us n - t) * d) := by ring
    rw [e, abs_le]
    constructor <;> nlinarith [(abs_le.1 ew).1, (abs_le.1 ew).2, (abs_le.1 eu).1, (abs_le.1 eu).2]
  rw [Real.dist_eq, show (f (ws n) - f (us n)) / (ws n - us n) - d =
      (f (ws n) - f (us n) - (ws n - us n) * d) / (ws n - us n) by field_simp,
    abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  nlinarith

/-- For `G` elliptic on `K`, `a < b` and `r` continuous on `[a, b]` with states in `K` there: at
a time in `(a, b)` where both coordinates are differentiable the frozen step functions converge to
the action density. -/
theorem frozenStep_tendsto {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn r (Icc a b)) (hmem : ∀ t ∈ Icc a b, r t ∈ K) {t : ℝ} (ht : t ∈ Ioo a b)
    (d₁ : DifferentiableAt ℝ (fun u => (r u).1) t) (d₂ : DifferentiableAt ℝ (fun u => (r u).2) t) :
    Tendsto (fun n => frozenStep G r a b (n + 1) t) atTop (𝓝 (G.energy (r t) (rate r t))) := by
  set k := fun n : ℕ => cellIndex a b (n + 1) t
  set us := fun n : ℕ => node a b (n + 1) (k n)
  set ws := fun n : ℕ => node a b (n + 1) (k n + 1)
  have spec := fun n : ℕ => cellIndex_spec (N := n + 1) hab n.succ_pos (Ioo_subset_Ico_self ht)
  have len : ∀ n : ℕ, ws n - us n = (b - a) / ((n + 1 : ℕ) : ℝ) := fun n => by
    simp only [ws, us]
    rw [node_succ]
    ring
  have hlen : Tendsto (fun n => ws n - us n) atTop (𝓝 0) := by
    simp only [len]
    exact (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 1)
  have hu : ∀ n, us n ≤ t := fun n => (spec n).2.1
  have hw : ∀ n, t ≤ ws n := fun n => (spec n).2.2.le
  have hlt : ∀ n, us n < ws n := fun n => (hu n).trans_lt (spec n).2.2
  have usMem : ∀ n, us n ∈ Icc a b := fun n => node_mem hab.le (spec n).1.le
  have usLim : Tendsto us atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => t - (ws n - us n))
      (h := fun _ => t) ?_ tendsto_const_nhds (fun n => ?_) hu
    · simpa using tendsto_const_nhds.sub hlen
    · linarith [hw n]
  have xLim : Tendsto (fun n => r (us n)) atTop (𝓝 (r t)) :=
    (hc t (Ioo_subset_Icc_self ht)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨usLim, Eventually.of_forall usMem⟩)
  have v₁ := slope_tendsto d₁.hasDerivAt hu hw hlt hlen
  have v₂ := slope_tendsto d₂.hasDerivAt hu hw hlt hlen
  have vLim : Tendsto (fun n => ((b - a) / ((n + 1 : ℕ) : ℝ))⁻¹ • (r (ws n) - r (us n))) atTop
      (𝓝 (rate r t)) := by
    refine (v₁.prodMk_nhds v₂).congr fun n => ?_
    rw [← len n]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
      rw [div_eq_inv_mul]
  exact energy_tendsto hG (hmem t (Ioo_subset_Icc_self ht))
    (Eventually.of_forall fun n => hmem _ (usMem n)) xLim vLim

/-- **Fatou.** Let `G` be elliptic on `K`, `a < b`, and `r` absolutely continuous on `[a, b]`
with states in `K` there. If for every `ε > 0` the frozen sums of `r` are eventually at most
`L + ε`, the action density of `r` is integrable on `(a, b]` and the action is at most `L`. -/
theorem action_le_of_frozen {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ}
    (hG : Elliptic G K lam Lam) {r : ℝ → Coord} {a b : ℝ} (hab : a < b) (hac : AC r a b)
    (hmem : ∀ t ∈ Icc a b, r t ∈ K) {L : ℝ}
    (hL : ∀ ε > 0, ∀ᶠ N in atTop, frozenSum G r a b N ≤ L + ε) :
    IntegrableOn (fun t => G.energy (r t) (rate r t)) (Ioc a b) ∧ G.action r a b ≤ L := by
  set F := fun t => G.energy (r t) (rate r t)
  have hc : ContinuousOn r (Icc a b) := by
    have := ac_continuousOn hac
    rwa [uIcc_of_le hab.le] at this
  have Fnn : ∀ t ∈ Ioc a b, 0 ≤ F t := fun t ht =>
    hG.energy_nonneg (hmem t (Ioc_subset_Icc_self ht)) _
  have Fmeas : AEStronglyMeasurable F (volume.restrict (Ioc a b)) :=
    energy_aestronglyMeasurable hG hc hmem
  set f : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (frozenStep G r a b (n + 1) t)
  have meas : ∀ n, Measurable (f n) := fun n => by
    have m₁ : Measurable (cellIndex a b (n + 1)) :=
      Measurable.nat_floor ((measurable_id.sub_const a).div_const _)
    have m₂ : Measurable (cellValue G r a b (n + 1) ∘ cellIndex a b (n + 1)) :=
      (measurable_from_nat (f := cellValue G r a b (n + 1))).comp m₁
    exact ENNReal.measurable_ofReal.comp m₂
  have conv : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Tendsto (fun n => f n t) atTop (𝓝 (ENNReal.ofReal (F t))) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hac.first.ae_differentiableAt, hac.second.ae_differentiableAt,
      (volume : Measure ℝ).ae_ne b] with t d₁ d₂ hb ht
    have ht' : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩
    have hu : t ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact Ioo_subset_Icc_self ht'
    exact ENNReal.tendsto_ofReal (frozenStep_tendsto hG hab hc hmem ht' (d₁ hu) (d₂ hu))
  have limEq : ∀ᵐ t ∂volume.restrict (Ioc a b),
      liminf (fun n => f n t) atTop = ENNReal.ofReal (F t) := by
    filter_upwards [conv] with t ht
    exact ht.liminf_eq
  have fatou := lintegral_liminf_le (μ := volume.restrict (Ioc a b)) (u := atTop) meas
  rw [lintegral_congr_ae limEq] at fatou
  have step : ∀ n, ∫⁻ t in Ioc a b, f n t = ENNReal.ofReal (frozenSum G r a b (n + 1)) :=
    fun n => lintegral_frozenStep hG hab hmem n.succ_pos
  simp only [step] at fatou
  have frozenNonneg : ∀ N, 0 < N → 0 ≤ frozenSum G r a b N := fun N hN =>
    Finset.sum_nonneg fun k hk => div_nonneg (hG.energy_nonneg (hmem _ (node_mem hab.le
      (Finset.mem_range.1 hk).le)) _) (div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)).le
  have bnd : ∀ ε > 0, ∫⁻ t in Ioc a b, ENNReal.ofReal (F t) ≤ ENNReal.ofReal (L + ε) := by
    intro ε hε
    refine fatou.trans (liminf_le_of_frequently_le' ?_)
    have ev := (tendsto_add_atTop_nat 1).eventually (hL ε hε)
    exact (ev.mono fun n hn => ENNReal.ofReal_le_ofReal hn).frequently
  have Lnn : ∀ ε > 0, 0 ≤ L + ε := fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hL ε hε).and (eventually_gt_atTop 0))
    exact (frozenNonneg _ (hN N le_rfl).2).trans (hN N le_rfl).1
  have fin : ∫⁻ t in Ioc a b, ENNReal.ofReal (F t) < ⊤ :=
    (bnd 1 one_pos).trans_lt ENNReal.ofReal_lt_top
  have nnae : 0 ≤ᵐ[volume.restrict (Ioc a b)] F :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ Fnn)
  have integ : IntegrableOn F (Ioc a b) := ⟨Fmeas, (hasFiniteIntegral_iff_ofReal nnae).2 fin⟩
  refine ⟨integ, ?_⟩
  have eq : G.action r a b = (∫⁻ t in Ioc a b, ENNReal.ofReal (F t)).toReal := by
    rw [SlabMetric.action, intervalIntegral.integral_of_le hab.le,
      integral_eq_lintegral_of_nonneg_ae nnae Fmeas]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [eq]
  exact ENNReal.toReal_le_of_le_ofReal (Lnn ε hε) (bnd ε hε)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
