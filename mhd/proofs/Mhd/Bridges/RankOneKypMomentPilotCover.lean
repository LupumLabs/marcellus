import Mhd.Bridges.RankOneKypMomentPilotCoverChecks
import Mhd.Bridges.RankOneKypMomentSparseCheck

/-! Kernel replay of the complete Pilot section of `tests/fixtures/rank_one_moment_cover.txt`. -/

namespace Mhd.RankOneKypMomentCover.Pilot

theorem geometry : Traversal.check (Sparse.matchesBox boxes) .Pilot instructions = true := by
  decide +kernel

theorem domains : ∀ n, Sparse.admissible (10^17) (boxes n) (witnesses n) = true := by
  decide +kernel

-- Rotating the indices preserves the same set of boxes but breaks the traversal.
example : Traversal.check (Sparse.matchesBox (fun i : Fin 14 => boxes (i + 1)))
    .Pilot instructions = false := by decide +kernel

example : Sparse.admissible 0 (boxes 0) (witnesses 0) = false := by decide +kernel

/-- Every closed cell of the pilot tree passes the 21 Bernstein coefficient tests
at the pilot margin, with the common weight denominator of 10²⁴ left implicit. -/
theorem covered (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Covered E .Pilot :=
  Sparse.cover geometry domains positive

end Mhd.RankOneKypMomentCover.Pilot
