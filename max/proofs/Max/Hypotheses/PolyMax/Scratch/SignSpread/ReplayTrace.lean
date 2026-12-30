import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceReversal
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayBoth
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayMultiplicity

/-! # Localized birth and death on one rational reversal

The two balls may be chosen disjoint, with the same radius. At the earlier
event the spatial count increases from zero to two. At the later event it
decreases from two to zero. Both signatures count the full nearby spatial
fiber. The first event receives no original start and the second does.
No count on the complement of these windows is inferred.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayTrace

open Filter Topology ReplaySites ReplayAxis ReplayEncounter ReplayBoth

set_option autoImplicit false
noncomputable section


open FoldHeight FoldDetRate TraceReversal

variable {s : ℝ}

theorem birth (h : Pair s) : ∀ᶠ R in 𝓝[>] (0:ℝ),
    Local p (q U) 0 (point s) (when s) (-1) R := by
  have u : 0 < U := by norm_num [U]
  have k := ReplayBracket.inside h.location
  have l := ReplayBracket.bounds h.location
  apply TraceReversal.count (active u 0) h.first.crit h.first.fold
  rw [when,ReplayReach.changed u l.1.le l.2.le,ReplayOrdinary.radial k]
  have neg : -1/(1-s)^2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (pow_pos (sub_pos.mpr k.2) _)
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (by norm_num) u) neg) h.orientation.1

theorem death (h : Pair s) : ∀ᶠ R in 𝓝[>] (0:ℝ),
    Local p (q U) 0 (point 0) (when 0) 1 R := by
  obtain ⟨x,a⟩ := h.occupied
  exact TraceReversal.death (active (by norm_num [U]) 0) a h.second.crit h.second.fold

theorem two_windows : ∃ s, Pair s ∧ ∀ᶠ R in 𝓝[>] (0:ℝ),
    Disjoint (Metric.ball (point s) R) (Metric.ball (point 0) R) ∧
    Local p (q U) 0 (point s) (when s) (-1) R ∧
    Local p (q U) 0 (point 0) (when 0) 1 R := by
  obtain ⟨s,h⟩ := both
  refine ⟨s,h,?_⟩
  have sep := half_pos (dist_pos.mpr h.different)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds sep),birth h,death h] with R b l r
  exact ⟨Metric.ball_disjoint_ball (by linarith),l,r⟩

theorem rational : ∀ᶠ N : ℕ in atTop,
    let u := ReplayRational.strength N
    let t := ReplayReach.time u 0
    (ReplaySheet.poly 1).rootMultiplicity 0 = 3 ∧
    {x | EndMap.Ends p (q u) 0 x t 0}.encard = 2 ∧
    ∀ᶠ R in 𝓝[>] (0:ℝ), Local p (q u) 0 0 t 1 R := by
  filter_upwards [ReplaySharp.sharp,ReplayRational.two] with N h k
  obtain ⟨_,_,_,x,_,_,a,_⟩ := k
  have live := active (zero_lt_one.trans (ReplayRational.big N)) 0
  exact ⟨ReplayMultiplicity.triple,h.2.2.2,
    TraceReversal.death live a h.2.1 h.2.2.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayTrace
