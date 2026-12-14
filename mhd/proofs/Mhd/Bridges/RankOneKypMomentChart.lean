import Mhd.Bridges.RankOneKypMomentCoverBridge
import Mhd.Frontiers.RankOneKypMomentNeighborhood
import Mhd.Frontiers.RankOneKypMomentBound

/-! Combine the three outer regions with the local split estimate. -/

namespace Mhd.RankOneKypMomentCover

open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open RankOneKypCollisionBase RankOneKypCompetitor RankOneKypCostSaturation
open RankOneKypMomentRigidity Continuation Survivors RankOneKypMovingInverse

noncomputable section

structure Chart (ρ t : ℝ) : Prop where
  lower : 1 ≤ ρ
  upper : ρ ≤ 11/10
  low : 1/5 ≤ t
  high : t ≤ 7/15

/-- A survivor misses the shared faces as well as the exterior. -/
structure Middle (ρ t : ℝ) : Prop where
  lower : 1 ≤ ρ
  upper : ρ < 503/500
  low : 3/10 < t
  high : t < 379/1000

structure Outer (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop where
  fast : Covered E .Fast
  low : Covered E .Low
  high : Covered E .High

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {ρ t C : ℝ} {c : Root}

theorem Middle.local_ratio (h : Middle ρ t) (c : Root) : |t-c.w/c.z| ≤ 1/25 := by
  have hl : 339/1000 < c.w/c.z := (lt_div_iff₀ c.z_pos).mpr
    (by linarith only [c.w_bounds.1, c.z_bounds.2])
  have hu : c.w/c.z < 17/50 := (div_lt_iff₀ c.z_pos).mpr
    (by linarith only [c.w_bounds.2, c.z_bounds.1])
  rw [abs_le]
  constructor <;> linarith only [hl, hu, h.low, h.high]

theorem Chart.speed (h : Chart ρ t) : ρ < 7/5 := by linarith only [h.upper]

theorem Chart.pivot_pos (h : Chart ρ t) (hC : 0 < C) : 0 < pivot C ρ := by
  have := coefficient_pos h.lower h.speed
  unfold pivot
  positivity

theorem Chart.trace_bound (h : Chart ρ t) (hc : C ≤ ceiling)
    (hs : s.Nine (pivot C ρ) ρ t) : s.S.trace ≤ 18263/5800 := by
  have hd : 198 ≤ 120*ρ*(7-5*ρ) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h.upper)
      (show 0 ≤ ρ-3/10 by linarith only [h.lower])]
  have hp : pivot C ρ ≤ 6/5 := by
    apply le_of_mul_le_mul_left _ (show 0 < 120*ρ*(7-5*ρ) by linarith only [hd])
    rw [cost_at_pivot h.lower h.speed]
    unfold ceiling at hc
    linarith only [hd, hc]
  exact hs.trace_bound hp (by rw [abs_of_pos (by linarith only [h.low] : 0 < t)]; exact h.high)

theorem Outer.middle (outer : Outer E) (h : Chart ρ t) (hC : 0 < C) (hc : C ≤ ceiling)
    (hs : s.Nine (pivot C ρ) ρ t) : Middle ρ t := by
  have hk := coefficient_pos h.lower h.speed
  have hp : pivot C ρ ≤ pivot ceiling ρ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hc hk.le) (by norm_num)) (by norm_num)
  have raised := hs.raise_pivot (h.pivot_pos hC) hp
  obtain ⟨hl, hu, ht, ht'⟩ := h
  have hr : ρ < 503/500 := by
    obtain ⟨box, hb, he⟩ := outer.fast
    cases hb
    by_contra! hn
    apply he _ s raised
    norm_num [Inside, Contains]
    (repeat' apply And.intro) <;> linarith
  refine ⟨hl, hr, ?_, ?_⟩
  · obtain ⟨box, hb, he⟩ := outer.low
    cases hb
    by_contra! hn
    apply he _ s raised
    norm_num [Inside, Contains, GRID]
    (repeat' apply And.intro) <;> linarith
  · obtain ⟨box, hb, he⟩ := outer.high
    cases hb
    by_contra! hn
    apply he _ s raised
    norm_num [Inside, Contains, GRID]
    (repeat' apply And.intro) <;> linarith

/-- Only the large estimate on the surviving middle is needed at the ceiling. -/
theorem no_competitor (c : Root) (outer : Outer ℝ)
    (floor : ∀ ⦃ρ t⦄, Middle ρ t → Large c ρ t ceiling) (ρ : ℝ) : ¬ Competitor c ρ := by
  intro bad
  obtain ⟨hl,hu,f,hf,ht,ht',hr,hp⟩ := bad.at_ceiling
  have chart : Chart ρ (f.V/f.Z) := ⟨hl,hu.le,ht.le,ht'.le⟩
  have hC : 0 < ceiling := by norm_num [ceiling]
  have hq := div_pos hC (coefficient_pos hl chart.speed)
  obtain ⟨_,_,_,hs,hτ⟩ := window_nine hf (zero_lt_one.trans_le hl) hq rfl hp
  have mid := outer.middle chart hC le_rfl hs
  exact (localize (floor mid) (mid.local_ratio c) hl le_rfl
    (chart.pivot_pos hC) hs).2.2.not_ge (hτ.mp hr)

/-- At the exact price both ratios and all moments are forced. -/
theorem exact_price (outer : Outer E) (h : Chart ρ t)
    (floor : ∀ ⦃ρ t⦄, Middle ρ t → Large c ρ t c.point.cost)
    (hC : 0 < C) (hc : C ≤ c.point.cost) (hs : s.Nine (pivot C ρ) ρ t) :
    C = c.point.cost ∧ ρ = 1 ∧ t = c.w/c.z ∧ s.Evaluates (collision c) := by
  have hu : C ≤ ceiling := by unfold ceiling; linarith only [hc,c.cost_bounds.2]
  have mid := outer.middle h hC hu hs
  exact rigidity (floor mid) (mid.local_ratio c) h.lower h.speed hc hC hs

end
end Mhd.RankOneKypMomentCover
