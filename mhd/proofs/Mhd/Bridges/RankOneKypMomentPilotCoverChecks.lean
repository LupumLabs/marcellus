import Mhd.Bridges.RankOneKypMomentPilotCoverData
import Mhd.Bridges.RankOneKypMomentSparse

/-! Replay all 294 coefficient matrices directly from the integral pilot rows. -/

namespace Mhd.RankOneKypMomentCover.Pilot

open Mhd.Certificates.PositiveDefinite Bernstein

set_option maxHeartbeats 6000000 in
/-- Each invocation of `decide +kernel` builds a separate auxiliary lemma. Splitting
on the leaf index bounds the live arithmetic expressions to one cell at a time. -/
theorem positive (n : Fin 14) :
    ∀ i j, check (coeff (boxes n) (Sparse.shifted (witnesses n) (10^17)) i j) = true := by
  fin_cases n <;> decide +kernel

end Mhd.RankOneKypMomentCover.Pilot
