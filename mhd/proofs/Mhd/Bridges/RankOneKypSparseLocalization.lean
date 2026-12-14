import Mhd.Bridges.RankOneKypOptimality
import Mhd.Frontiers.RankOneKypFiniteSearch
import Mhd.Frontiers.RankOneKypGrowthData

/-! Localization of feasible sparse designs approaching the collision price. -/

namespace Mhd.RankOneKypSparseLocalization

open Filter Topology RankOneKypMomentCover RankOneKypCollisionBase
open RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypSparseChart
open RankOneKypOptimality RankOneKypGrowthData RankOneKypFiniteSearch

noncomputable section

private abbrev Chart := (Fin 7 → ℝ) × ℝ

private def encode (p : ReducedPoint) : Chart := (coordinates p, p.ρ)

private def decode (u : Chart) : ReducedPoint :=
  ⟨u.1 0, u.1 1, u.1 2, u.1 3, u.1 4, u.1 5, u.1 6, u.2⟩

private theorem decode_encode (p : ReducedPoint) : decode (encode p) = p := rfl

private theorem encode_decode (u : Chart) : encode (decode u) = u := by
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> rfl

private def cap : ℝ := 11 * frequencyCap ^ 2

private def box : Set Chart :=
  Set.Icc (fun _ => -cap) (fun _ => cap) ×ˢ Set.Icc 1 (7 / 5 - 15 / (32 * frequencyCap ^ 2))

private theorem mem_box {p : ReducedPoint} (hf : OuterFeasible p) (hc : p.cost ≤ 231) :
    encode p ∈ box := by
  have h := outer_low_cost_box hf hc
  refine ⟨?_, h.ratio_lower, h.ratio_upper⟩
  have hs : 3 / 4 ≤ cap := by norm_num [cap, frequencyCap]
  have hw : |p.W| ≤ cap := by
    rw [abs_of_pos hf.W_pos]
    exact h.frequency_upper.le.trans (by norm_num [cap, frequencyCap])
  have hb : ∀ i, |coordinates p i| ≤ cap := by
    intro i
    fin_cases i
    · exact hf.x_bound.trans hs
    · exact hf.z_bound.trans hs
    · exact hf.w_bound.trans hs
    · exact hf.y_bound.trans hs
    · exact h.scaled_rotation_bound.1.le
    · exact h.scaled_rotation_bound.2.le
    · exact hw
  exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

private theorem closed_endpoint {t : Chart → ℝ} (ht : Continuous t) :
    IsClosed {u : Chart | Endpoint (decode u) (t u)} := by
  have he : ∀ (p : ReducedPoint) (s : ℝ), Endpoint p s ↔
      p.DiagonalFeasible s ∧ 0 ≤ p.det14 s ∧ 0 ≤ p.det23 s :=
    fun _ _ => ⟨fun h => ⟨h.diagonal, h.block14, h.block23⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [he, ReducedPoint.DiagonalFeasible, Set.setOf_and]
  repeat' apply IsClosed.inter
  all_goals
    apply isClosed_le continuous_const
    simp only [ReducedPoint.det14, ReducedPoint.det23, ReducedPoint.p1, ReducedPoint.p2,
      ReducedPoint.p3, ReducedPoint.p4, ReducedPoint.p14, ReducedPoint.p23, decode]
    fun_prop

private def admissible (p : ReducedPoint) : Prop :=
  2 / 3 ≤ p.W ∧ 0 ≤ p.A ∧ 0 ≤ p.B ∧ Endpoint p 1 ∧ Endpoint p p.ρ

private theorem closed_admissible : IsClosed {u : Chart | admissible (decode u)} := by
  simp only [admissible, Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    ((closed_endpoint (t := fun _ => 1) continuous_const).inter
      (closed_endpoint continuous_snd))))
  all_goals
    apply isClosed_le continuous_const
    unfold decode
    fun_prop

private theorem unique (outer : Outer ℝ) (r : Root) {p : ReducedPoint}
    (hW : 0 < p.W) (hl : 1 ≤ p.ρ) (hu : p.ρ < 7 / 5)
    (h₁ : Endpoint p 1) (hρ : Endpoint p p.ρ) (ha : 0 ≤ p.A) (hb : 0 ≤ p.B)
    (hc : p.cost ≤ r.point.cost) : p = r.point := by
  obtain ⟨hU, hA, hB, hw, hr⟩ := (terminal_sublevel_iff outer r).mp
    ⟨terminal_of_endpoints hW hl hu h₁ hρ, div_nonneg ha hW.le, div_nonneg hb hW.le, hc⟩
  have hid (q : ReducedPoint) (hq : 0 < q.W) :
      ofStorage (storage q) (q.A / q.W) (q.B / q.W) q.W q.ρ = q := by
    dsimp only [ofStorage]
    rw [mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hq.ne']
    rfl
  calc
    p = ofStorage (storage p) (p.A / p.W) (p.B / p.W) p.W p.ρ := (hid p hW).symm
    _ = r.point := by rw [hU, hA, hB, hw, hr]; exact hid r.point r.W_pos

variable (outer : Outer ℝ) (r : Root) {ι : Type*} {l : Filter ι} {p : ι → ReducedPoint}
    (hf : ∀ᶠ i in l, OuterFeasible (p i)) (ha : ∀ᶠ i in l, 0 ≤ (p i).A)
    (hb : ∀ᶠ i in l, 0 ≤ (p i).B) (hc : Tendsto (fun i => (p i).cost) l (𝓝 r.point.cost))

include outer hf ha hb hc

/-- Compactness excludes escape of the rotations and degeneration of either
frequency bound. Each cluster point therefore solves the terminal problem. -/
theorem tendsto_chart :
    Tendsto (fun i => (coordinates (p i), (p i).ρ)) l (𝓝 (coordinates r.point, (1 : ℝ))) := by
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hc' := hc.eventually (gt_mem_nhds (show r.point.cost < 231 by linarith only [r.cost_bounds.2]))
  change map (fun i => encode (p i)) l ≤ 𝓝 (encode r.point)
  refine hk.le_nhds_of_unique_clusterPt ?_ ?_
  · exact (hf.and hc').mono fun _ h => mem_box h.1 h.2.le
  intro u hu hcl
  have h : MapClusterPt u l (fun i => encode (p i)) := hcl
  have had : admissible (decode u) := by
    apply closed_admissible.mem_of_mapClusterPt h
    filter_upwards [hf, ha, hb] with i hi hia hib
    rw [decode_encode]
    exact ⟨hi.W_lower, hia, hib, ⟨hi.diag_one, hi.det14_one, hi.det23_one⟩,
      hi.diag_rho, hi.det14_rho, hi.det23_rho⟩
  obtain ⟨hW, hA, hB, h₁, hρ⟩ := had
  have hcost : Continuous (fun v => (decode v).cost) := by
    unfold ReducedPoint.cost decode
    fun_prop
  have hj := h.continuousAt_comp (f := fun v => (decode v).cost) hcost.continuousAt
  simp only [MapClusterPt, Function.comp_def, decode_encode] at hj
  have he := eq_of_nhds_neBot (hj.mono hc).neBot
  have he' := unique outer r (lt_of_lt_of_le (by norm_num) hW) hu.2.1
    (hu.2.2.trans_lt (by norm_num [frequencyCap])) h₁ hρ hA hB he.le
  exact (encode_decode u).symm.trans (congrArg encode he')

/-- All seven retained coordinates converge in the nonnegative rotation chart. -/
theorem tendsto_coordinates :
    Tendsto (fun i => coordinates (p i)) l (𝓝 (coordinates r.point)) :=
  (tendsto_chart outer r hf ha hb hc).fst_nhds

/-- The radius entering the local quadratic growth estimate tends to zero. -/
theorem tendsto_distSq : Tendsto (fun i => distSq r (p i)) l (𝓝 0) := by
  have h : Continuous (fun v : Fin 7 → ℝ => sqNorm (v - coordinates r.point)) := by
    unfold sqNorm
    fun_prop
  have ht := h.continuousAt.tendsto.comp (tendsto_coordinates outer r hf ha hb hc)
  simpa only [Function.comp_def, distSq, displacement, sub_self, sqNorm, Pi.zero_apply,
    sq, mul_zero, Finset.sum_const_zero] using ht

end
end Mhd.RankOneKypSparseLocalization
