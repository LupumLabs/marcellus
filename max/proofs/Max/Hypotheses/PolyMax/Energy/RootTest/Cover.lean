import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Finite ball covers of compact sets of small Hausdorff dimension -/

namespace Max.Hypotheses.PolyMax.Energy.RootTest

open Filter Topology MeasureTheory Set Metric
open scoped ENNReal NNReal

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {s : Set X}

private theorem enlarge {a : ℝ} (ha : 0 < a) {b : ℝ≥0∞} (hb : b ≠ ∞)
    {δ : ℝ} (h : b.toReal < δ) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ r : ℝ, b.toReal < r ∧ r < δ ∧ ENNReal.ofReal (r ^ a) ≤ b ^ a + e := by
  have c := ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const ha.le)
  have lt : ENNReal.ofReal (b.toReal ^ a) < b ^ a + e := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha.le, ENNReal.ofReal_toReal hb]
    exact ENNReal.lt_add_right (ENNReal.rpow_ne_top_of_nonneg ha.le hb) he.ne'
  have l : ∀ᶠ r in 𝓝[>] b.toReal, ENNReal.ofReal (r ^ a) < b ^ a + e :=
    ((c.tendsto _).eventually (gt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds
  have u : ∀ᶠ r in 𝓝[>] b.toReal, r < δ :=
    (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds
  exact ((l.and u).and self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, h.1.2, h.1.1.le⟩

/-- The balls can be centered on the set, with strictly positive radii
smaller than a prescribed threshold. -/
theorem small_cover (compact : IsCompact s) (ne : s.Nonempty) {a : ℝ≥0}
    (dim : dimH s < a) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (c : ℕ → X) (r : ℕ → ℝ) (I : Finset ℕ),
      (∀ i, c i ∈ s) ∧ (∀ i, 0 < r i) ∧ (∀ i, r i < δ) ∧
      s ⊆ ⋃ i ∈ I, ball (c i) (r i) ∧ (∑ i ∈ I, r i ^ (a : ℝ)) < ε := by
  have ha : (0:ℝ) < a := by exact_mod_cast ENNReal.coe_pos.mp (bot_le.trans_lt dim)
  have h := hausdorffMeasure_of_dimH_lt dim
  rw [Measure.hausdorffMeasure_apply, ENNReal.iSup_eq_zero] at h
  have small := ENNReal.iSup_eq_zero.mp (h (ENNReal.ofReal (δ/2))) (ENNReal.ofReal_pos.mpr
    (by positivity))
  have epos := ENNReal.half_pos (ENNReal.ofReal_pos.mpr hε).ne'
  have ex := small.trans_lt epos
  simp only [iInf_lt_iff] at ex
  obtain ⟨t, cov, size, cost⟩ := ex
  have fin (i) : ediam (t i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (size i)
  have diam (i) : (ediam (t i)).toReal < δ := by
    have u := ENNReal.toReal_mono ENNReal.ofReal_ne_top (size i)
    rw [ENNReal.toReal_ofReal (by positivity)] at u
    linarith
  obtain ⟨e, ep, es⟩ := ENNReal.exists_pos_sum_of_countable' epos.ne' ℕ
  choose r lower upper bound using fun i => enlarge ha (fin i) (diam i) (ep i)
  have center (i : ℕ) : ∃ x ∈ s, s ∩ t i ⊆ ball x (r i) := by
    by_cases hi : (s ∩ t i).Nonempty
    · obtain ⟨x, xs, xt⟩ := hi
      refine ⟨x, xs, fun y hy => ?_⟩
      exact (dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.mpr (fin i)) hy.2 xt).trans_lt
        (lower i)
    exact ⟨ne.some, ne.some_mem, fun y hy => (hi ⟨y,hy⟩).elim⟩
  choose c cs inc using center
  have all : s ⊆ ⋃ i, ball (c i) (r i) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cov hx)
    exact mem_iUnion.mpr ⟨i, inc i ⟨hx,hi⟩⟩
  obtain ⟨I, cover⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_ball) all
  have rp (i) := ENNReal.toReal_nonneg.trans_lt (lower i)
  refine ⟨c, r, I, cs, rp, upper, cover, (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (rp i).le _]
  refine (Finset.sum_le_sum fun i _ => bound i).trans_lt ((ENNReal.sum_le_tsum I).trans_lt ?_)
  rw [ENNReal.tsum_add]
  have eq (i) : (⨆ _ : (t i).Nonempty, ediam (t i) ^ (a:ℝ)) = ediam (t i) ^ (a:ℝ) := by
    rcases eq_empty_or_nonempty (t i) with h | h
    · simp [h, ENNReal.zero_rpow_of_pos ha]
    simp [h]
  simp_rw [eq] at cost
  exact (ENNReal.add_lt_add cost es).trans_eq (ENNReal.add_halves _)

end
end Max.Hypotheses.PolyMax.Energy.RootTest
