import Mhd.Bridges.RankOneKypSupportBridge
import Mhd.Frontiers.RankOneKypMomentNeighborhood

/-! Combine the local moment estimate with support certificates. -/

namespace Mhd.RankOneKypSupportBridge

open RankOneKypCollisionBase RankOneKypTagged RankOneKypCompetitor
open RankOneKypSparseLift RankOneKypCostSaturation RankOneKypMomentRigidity.Continuation

/-- At each rotation pair, enclose the transverse ratio or supply a checked cut. -/
theorem no_competitor_of_local_cover (c : Root) (ρ : ℝ)
    (cover : ∀ a b : ℝ, 0 < a → 0 < b →
      let q := ceiling / coefficient ρ
      (∀ s, Feasible s a b ρ q → sizeSq s ≤ radiusSq q → Near c ρ (s.V/s.Z)) ∨
        CheckedCut a b ρ q) : ¬ Competitor c ρ :=
  no_competitor_of_cover_or_region c ρ (Near c ρ)
    (fun _ hf _ _ hn => near_exclusion hf hn (by norm_num [ceiling]) le_rfl) cover

end Mhd.RankOneKypSupportBridge
