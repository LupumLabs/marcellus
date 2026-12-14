import Mhd.Bridges.RankOneKypMomentChecker
import Mhd.Bridges.RankOneKypMomentChart
import Mhd.Frontiers.RankOneKypMomentCentral

/-! A closed proof of the middle leaves only three integer checks. -/

namespace Mhd.RankOneKypMomentCover

open RankOneKypCollisionBase RankOneKypCompetitor RankOneKypCostSaturation
open RankOneKypMomentRigidity Continuation Survivors RankOneKypMovingInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {ρ t C : ℝ} {c : Root}

theorem Middle.large (h : Middle ρ t) (hc : c.point.cost ≤ C) (hu : C ≤ ceiling) :
    Large c ρ t C :=
  Central.large c h.lower h.upper.le (h.local_ratio c) hc hu

private theorem price_le (c : Root) : c.point.cost ≤ ceiling := by
  unfold ceiling
  linarith only [c.cost_bounds.2]

theorem Outer.no_competitor (outer : Outer ℝ) (c : Root) (ρ : ℝ) : ¬ Competitor c ρ :=
  RankOneKypMomentCover.no_competitor c outer (fun _ _ h => h.large (price_le c) le_rfl) ρ

theorem Outer.exact_price (outer : Outer E) (h : Chart ρ t)
    (hC : 0 < C) (hc : C ≤ c.point.cost) (hs : s.Nine (pivot C ρ) ρ t) :
    C = c.point.cost ∧ ρ = 1 ∧ t = c.w/c.z ∧ s.Evaluates (collision c) :=
  RankOneKypMomentCover.exact_price outer h (fun _ _ mid => mid.large le_rfl (price_le c))
    hC hc hs

/-- The pilot is redundant for the outer theorem. -/
structure Evidence where
  fast : Replay.Cover
  low : Replay.Cover
  high : Replay.Cover

namespace Evidence

def check (e : Evidence) : Bool :=
  Replay.verify .Fast e.fast && Replay.verify .Low e.low && Replay.verify .High e.high

theorem outer {e : Evidence} (h : e.check = true) : Outer E := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨Replay.sound h.1.1, Replay.sound h.1.2, Replay.sound h.2⟩

theorem no_competitor {e : Evidence} (h : e.check = true) (c : Root) (ρ : ℝ) :
    ¬ Competitor c ρ :=
  (outer h).no_competitor c ρ

end Evidence
end Mhd.RankOneKypMomentCover
