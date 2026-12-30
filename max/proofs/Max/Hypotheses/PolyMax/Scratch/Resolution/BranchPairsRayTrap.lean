import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayBasin
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayUniform

/-! # Arbitrarily deep confinement on a positive set of directions

For each m≥1 use 2m+2 labels. A fixed relative input ball preserves
2m+1 near zeros, and for every generic array there, the same 2m of
these starts are confined along every regular ray in the strip.
First singular contact occurs by K·2h(t h²)^m. The whole route and
its off-site limits stay strictly below any fixed relative field
level, compared both to nearest gap times unsigned slope and to
the strongest signed defect moment.

The factor B is fixed before t and h shrink, with no relation
required between them. The construction gives a linear number
of starts. It is no counterexample to a polynomial count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTrap

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsGeneric BranchPairsRayBasin BranchPairsRayLow Filter Topology Metric
open BranchPairsScale (size)

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space}

def Trapped (a : Data (N m)) (B R h δ : ℝ) :=
  Packet a R h (1/2) ∧ ∃ z, Basin a z B R h δ

theorem common (mp : 0 < m) (good : Good u) :
    ∃ R > 0, ∃ c > 0, ∃ K > 0, ∀ B : ℝ,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        ∀ a ∈ ball (data u w) (c*size m w.1 w.2),
          Generic a → Trapped a B R w.2 (K*size m w.1 w.2) := by
  obtain ⟨R,rp,stable⟩ := BranchPairsRobust.common mp good
  obtain ⟨b,bp,loc⟩ := stable (1/2) (by norm_num) (by norm_num)
  obtain ⟨r,rr,e,ep,K,kp,wall⟩ := BranchPairsRayUniform.common mp good
  let c := min b e
  refine ⟨R,rp,c,lt_min bp ep,K,kp,fun B => ?_⟩
  have fit (s) (sp : 0 < s) : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.2*(2*(m:ℝ)+1) < s :=
    (continuousAt_snd.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using sp))
  have valid := transfer ((unsigned mp good B).and (BranchPairsRayRank.uniform mp good)) c
  filter_upwards [loc,wall,fit R rp,fit r rr,valid,BranchPairsDrop.slack mp K,
    continuousAt_snd.eventually (gt_mem_nhds zero_lt_one)]
    with w atRoots shield fits fitr pass low short tp hp a ha generic
  have pos := BranchPairsMargin.positive m tp hp
  have near := ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left b e) pos.le) ha
  have pkt := packet hp (by norm_num : (1:ℝ)/2 < 1) fits generic (atRoots tp hp _ near)
  have guard := shield tp hp a
    (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right b e) pos.le) ha)
  refine ⟨pkt,assemble mp hp fitr pkt guard ((low tp hp).1.trans short) ?_⟩
  intro y hy
  exact pass a ha y (by simpa [zone] using hy)

theorem frequent (mp : 0 < m) (good : Good u) :
    ∃ R > 0, ∃ K > 0, ∀ B : ℝ,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        ∃ᶠ a in 𝓝 (data u w), Trapped a B R w.2 (K*size m w.1 w.2) := by
  obtain ⟨R,rp,c,cp,K,kp,safe⟩ := common mp good
  have hn : 4 ≤ N m := by unfold N; omega
  refine ⟨R,rp,K,kp,fun B => ?_⟩
  filter_upwards [safe B,(close u).eventually (signs u).eventually_nhds]
    with w ok near tp hp
  have bound := ball_mem_nhds (data u w) (mul_pos cp (BranchPairsMargin.positive m tp hp))
  refine ((SignSpread.GenericDense.full hn (data u w)).and_eventually (near.and bound)).mono ?_
  rintro a ⟨⟨prep,gp,all⟩,same,inside⟩
  exact ok tp hp a inside ⟨prep,gp,all,same⟩

theorem family (m : ℕ) (mp : 0 < m) :
    ∃ u : Idx m → Space, Good u ∧ ∃ R > 0, ∃ K > 0, ∀ B : ℝ,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        ∃ᶠ a in 𝓝 (data u w), Trapped a B R w.2 (K*size m w.1 w.2) := by
  obtain ⟨u,good⟩ := BranchPairsDirections.choose m
  exact ⟨u,good,frequent mp good⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTrap
