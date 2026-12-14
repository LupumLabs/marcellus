import Mhd.Bridges.RankOneKypSparseLocalization
import Mhd.Bridges.RankOneKypStrictPrice
import Mhd.Frontiers.RankOneKypSparseLimit
import Mhd.Frontiers.RankOneKypStrictSignFold

/-! Exact first-order sparse infimum along the positive quadratic opening. -/

namespace Mhd.RankOneKypSparseAsymptotic

open Filter Topology RankOneKypCollisionBase RankOneKypLowerCertificates
open RankOneKypTailBounds RankOneKypMomentCover RankOneKypOptimality
open RankOneKypSparseLimit RankOneKypSparseLocalization RankOneKypStrictTangent
open RankOneKypStrictProfile

noncomputable section

/-- A different design may be chosen at every positive scale. -/
theorem uniform_lower (outer : Outer ℝ) (r : Root) {c : ℝ}
    (hc : 0 ≤ c) (hlt : c < sparsePrice r 0 1 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p, Trial p η → r.point.cost + c * η < p.cost := by
  by_contra h
  obtain ⟨η, hη, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at hbad
  choose q hq hj using hbad
  let p := fun i => signFold (q i)
  have ht (i : ℕ) : Trial (p i) (η i) :=
    ⟨(hq i).1, RankOneKypStrictSignFold.fold_strict (hq i).2⟩
  have hf := Eventually.of_forall (f := atTop) fun i => (ht i).outer
  have ha := Eventually.of_forall (f := atTop) fun i => (hq i).outer.fold_A_pos.le
  have hb := Eventually.of_forall (f := atTop) fun i => (hq i).outer.fold_B_pos.le
  have hcost : Tendsto (fun i => (p i).cost) atTop (𝓝 r.point.cost) := by
    have hz := hη.mono_right nhdsWithin_le_nhds
    have hu : Tendsto (fun i => r.point.cost + c * η i) atTop (𝓝 r.point.cost) := by
      simpa using (hz.const_mul c).const_add r.point.cost
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => cost_le_of_outer outer r (ht i).outer) hj
  obtain ⟨i, hi⟩ := (local_lower r hc hlt hη (tendsto_coordinates outer r hf ha hb hcost)
    (tendsto_distSq outer r hf ha hb hcost)).exists
  exact (hi (ht i)).not_ge (hj i)

/-- All rotation signs and all real frequencies in the four-entry storage family. -/
def attainable (η : ℝ) := costs (Set.range storage) (η^2) η (η^2)

theorem mem_iff {η J : ℝ} : J ∈ attainable η ↔ ∃ p, Trial p η ∧ p.cost = J := by
  constructor
  · rintro ⟨_, a, b, W, ⟨q, rfl⟩, hf, rfl⟩
    let p := ofStorage (storage q) a b W (1 + η ^ 2)
    have ha : p.A / p.W = a := mul_div_cancel_left₀ _ hf.w_pos.ne'
    have hb : p.B / p.W = b := mul_div_cancel_left₀ _ hf.w_pos.ne'
    refine ⟨p, ⟨rfl, ?_⟩, rfl⟩
    rw [ha, hb]
    exact hf
  · rintro ⟨p, ⟨hρ, hf⟩, rfl⟩
    refine ⟨storage p, p.A / p.W, p.B / p.W, p.W, ⟨p, rfl⟩, ?_, ?_⟩
    · rwa [← hρ]
    · rw [← hρ]; rfl

/-- The infimum is over actual strict witnesses, with positive margin and speed gap. -/
def value (η : ℝ) := sInf (attainable η)

theorem upper {c : ℝ} (hc : sparsePrice root 0 1 0 < c) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ J ∈ attainable η, J < root.point.cost + c * η := by
  filter_upwards [h1_sparse root hc] with η h
  obtain ⟨p, hρ, hf, hj⟩ := h
  exact ⟨p.cost, mem_iff.mpr ⟨p, ⟨hρ, hf⟩, rfl⟩, hj⟩

theorem lower {c : ℝ} (hc : 0 ≤ c) (hlt : c < sparsePrice root 0 1 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), root.point.cost + c * η ≤ value η := by
  filter_upwards [uniform_lower (Separator.outer ℝ) root hc hlt,
    upper (lt_add_one (sparsePrice root 0 1 0))] with η hl hu
  obtain ⟨J, hJ, _⟩ := hu
  apply le_csInf (s := attainable η) ⟨J, hJ⟩
  intro K hK
  obtain ⟨p, hp, rfl⟩ := mem_iff.mp hK
  exact (hl p hp).le

/-- The slope of the infimum allows the witness to vary with the scale. -/
theorem slope :
    Tendsto (fun η => (value η - RankOneKypSharpPrice.price) / η)
      (𝓝[>] (0 : ℝ)) (𝓝 (sparsePrice root 0 1 0)) := by
  have hpos : 3003.28 ≤ sparsePrice root 0 1 0 := by
    rw [sparse_price_eq]
    exact RankOneKypSparsePremium.pencil_axis_lower root
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hc, hlt⟩ := exists_between (max_lt ha (show 0 < sparsePrice root 0 1 0 by
      linarith only [hpos]))
    filter_upwards [lower (le_max_right _ _ |>.trans hc.le) hlt,
      self_mem_nhdsWithin] with η h hη
    refine lt_of_lt_of_le ((le_max_left _ _).trans_lt hc) ((le_div_iff₀ hη).mpr ?_)
    unfold RankOneKypSharpPrice.price
    linarith only [h]
  · intro b hb
    filter_upwards [upper hb, self_mem_nhdsWithin] with η h hη
    obtain ⟨J, hJ, hj⟩ := h
    have hu : value η < J := (certify hJ).upper
    apply (div_lt_iff₀ hη).mpr
    unfold RankOneKypSharpPrice.price
    linarith only [hu, hj]

/-- One fixed five-coordinate direction beats the infimum over all moving
four-coordinate designs by any slope strictly below the nuclear premium. -/
theorem separation {c : ℝ} (hc : c < RankOneKypSparsePremium.premium root) :
    ∃ d : RankOneKypJointVariation.Direction, Extended (mode root) d ∧ d.ρ = 0 ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), (attainable η).Nonempty ∧
        arcFeasible root d 1 0 η ∧ arcCost root d η + c * η < value η := by
  have hgap : price root 0 1 0 + c < sparsePrice root 0 1 0 := by
    rw [nuclear_premium root zero_le_one, one_mul]
    exact add_lt_add_right hc _
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_sub_iff_add_lt.mpr hgap)
  obtain ⟨d, hρ, hd, he⟩ := full_recovery root le_rfl zero_lt_one le_rfl hb
  refine ⟨d, hd, hρ, ?_⟩
  filter_upwards [he, slope.eventually_const_lt (lt_sub_iff_add_lt.mp hb'),
    upper (lt_add_one (sparsePrice root 0 1 0)), self_mem_nhdsWithin] with η h hl hu hη
  obtain ⟨J, hJ, _⟩ := hu
  refine ⟨⟨J, hJ⟩, h.1, ?_⟩
  have hlow := (lt_div_iff₀ hη).mp hl
  unfold RankOneKypSharpPrice.price at hlow
  linarith only [h.2, hlow]

end
end Mhd.RankOneKypSparseAsymptotic
