import Mhd.Frontiers.HallRateInterpolation

/-! The weak contrast-penalty regions are compact, including zero penalty.
Restricting the two mixed entries to agree cuts out the common designs
before projection. A single closedness argument yields both minimum rates. -/

namespace Mhd.HallContrast
noncomputable section
open Set Filter Topology

namespace SplitDesign

private abbrev Point := (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ

private def unpack (x : Point) : SplitDesign :=
  let p := x.2.1
  ⟨⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,x.2.2.1,x.2.2.2⟩

private def graph : Set Point :=
  Icc ((0,0),(1/4,-(7/20),1/2,0),1/4,-(7/20))
      ((3/5,1/4),(9/20,-(3/20),7/10,7/10),9/20,-(3/20)) ∩
    {x | (unpack x).Weak x.1.1 x.1.2}

private theorem graph_compact : IsCompact graph := by
  refine isCompact_Icc.inter_right ?_
  simp only [Weak, setOf_and, Block.Weak, setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le continuous_const ?_
    simp only [left, right, Block.eval, Block.penalize, ratio, unpack, fast]
    fun_prop

private theorem mem_graph {P : SplitDesign} {c ε : ℝ} (h : P.Weak c ε)
    (hc : 0 ≤ c) (he : 0 ≤ ε) :
    ((c,ε),(P.slow.X,P.slow.Y,P.slow.Z,P.slow.L),P.fastX,P.fastY) ∈ graph := by
  have hw := h.relax he
  obtain ⟨a,b,d,e,f,g,i,j⟩ := hw.slow.bounds
  obtain ⟨ha,hb⟩ := hw.2.2.1.diagonal
  obtain ⟨hd,hf⟩ := hw.2.2.2.diagonal
  norm_num [fast,left,right,ratio,Block.penalize] at ha hb hd hf
  have hz := mul_nonneg hc (sub_nonneg.mpr f)
  have hm : c ≤ 3/5 := by linarith only [hb,hf,f,hz]
  have hx : P.fastX ≤ 9/20 := by linarith only [ha,hb,hf]
  have hy : P.fastY ≤ -(3/20) := by linarith only [hf,f,hz,hc]
  have hy' : -(7/20) ≤ P.fastY := by linarith only [hb]
  have hx' : 1/4 ≤ P.fastX := by linarith only [hd]
  exact ⟨⟨⟨⟨hc,he⟩,⟨a,d,f,i⟩,hx',hy'⟩,⟨hm,(slow_penalty_lt ⟨h.1,h.2.1⟩ he).le⟩,⟨b,e,g,j⟩,hx,hy⟩,h⟩

theorem region_compact :
    IsCompact {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ ∃ P : SplitDesign, P.Weak x.1 x.2} := by
  convert graph_compact.image continuous_fst using 1
  ext x
  constructor
  · rintro ⟨hc,he,P,h⟩
    exact ⟨_,mem_graph h hc he,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.1.1.1.1,hy.1.1.1.2,unpack y,hy.2⟩

theorem common_region_compact :
    IsCompact {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ ∃ p, HallContrast.Weak p x.1 x.2} := by
  have hk : IsCompact (graph ∩ {x | x.2.1.1 = x.2.2.1 ∧ x.2.1.2.1 = x.2.2.2}) := by
    simp only [setOf_and]
    exact graph_compact.inter_right ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop)))
  convert hk.image continuous_fst using 1
  ext x
  constructor
  · rintro ⟨hc,he,p,h⟩
    exact ⟨_,⟨mem_graph (P := common p) h hc he,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨y,⟨a,b,d,e⟩,u,v⟩,⟨hy,hx,hY⟩,rfl⟩
    change a = u at hx
    change b = v at hY
    subst u v
    exact ⟨hy.1.1.1.1,hy.1.1.1.2,⟨a,b,d,e⟩,hy.2⟩

/-- Continuous strict inequalities on every maximizing design hold
uniformly for all weak designs near the endpoint. -/
theorem eventually_positive {k : ℝ} (hk : 0 < k)
    (upper : ∀ {P : SplitDesign} {c}, P.Weak c 0 → c ≤ k) {f : SplitDesign → ℝ}
    (hf : Continuous fun x : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ =>
      f ⟨⟨x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2⟩,x.2.1,x.2.2⟩)
    (h : ∀ P : SplitDesign, P.Weak k 0 → 0 < f P) :
    ∀ᶠ c in 𝓝[<] k, ∀ P : SplitDesign, P.Weak c 0 → 0 < f P := by
  let bad := graph ∩ {x | f (unpack x) ≤ 0}
  have compact : IsCompact bad :=
    graph_compact.inter_right (isClosed_le (hf.comp continuous_snd) continuous_const)
  have hc := (eventually_gt_nhds hk).filter_mono (nhdsWithin_le_nhds (s := Iio k))
  by_cases hn : bad.Nonempty
  · obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn hn
      (continuous_fst.comp continuous_fst).continuousOn
    have hw := hx.1.2.relax hx.1.1.1.1.2
    have ht : x.1.1 < k := (upper hw).lt_of_ne fun he =>
      (h (unpack x) (he ▸ hw)).not_ge hx.2
    filter_upwards [hc,(eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with c hc hlt
    intro P hp
    exact lt_of_not_ge fun hbad => hlt.not_ge (hmax (show
      ((c,0),(P.slow.X,P.slow.Y,P.slow.Z,P.slow.L),P.fastX,P.fastY) ∈ bad from
      ⟨mem_graph hp hc.le le_rfl,hbad⟩))
  filter_upwards [hc] with c hc
  intro P hp
  exact lt_of_not_ge fun hbad => hn ⟨_,mem_graph hp hc.le le_rfl,hbad⟩

end SplitDesign

/-- Pull a closed penalty region back to rates, away from the pole at zero. -/
theorem least_of_closed_region {F : ℝ → ℝ → Prop} {c : ℝ}
    (hk : IsCompact {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ F x.1 x.2})
    (hc : 0 ≤ c) (h : ∃ l : ℝ, 2 ≤ l ∧ F c (l^2)⁻¹) :
    ∃ L : ℝ, 2 ≤ L ∧ F c (L^2)⁻¹ ∧ ∀ l : ℝ, 2 ≤ l → F c (l^2)⁻¹ → L ≤ l := by
  let S := {l : ℝ | 2 ≤ l ∧ F c (l^2)⁻¹}
  have hs : IsClosed S := by
    have hf : Continuous fun l => (c,ratePenalty l) := by fun_prop
    convert (isClosed_Ici (a := (2 : ℝ))).inter (hk.isClosed.preimage hf) using 1
    ext l
    change (2 ≤ l ∧ _) ↔ 2 ≤ l ∧ 0 ≤ c ∧ 0 ≤ ratePenalty l ∧ F c (ratePenalty l)
    exact and_congr_right fun hl => by
      rw [ratePenalty_eq hl]
      simp [hc,inv_nonneg.mpr (sq_nonneg l)]
  have hb : BddBelow S := ⟨2,fun _ h => h.1⟩
  have hm := hs.csInf_mem h hb
  exact ⟨_,hm.1,hm.2,fun _ hl h => csInf_le hb ⟨hl,h⟩⟩

end
end Mhd.HallContrast
