import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At7
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At14
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At19
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At23
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At26
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At29
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At31
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At33
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At35
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At37
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At39
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At41
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At43
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At45
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At46
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At47
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At48
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep10At49

/-! Complete exact input-list coverage for a single ordered pair. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair10

open ArchivedCorrection (ArchiveRow secondRows)

private def blocks : List (List ArchiveRow) :=
  [rightBlock 0 0 7,
    rightBlock 0 7 7,
    rightBlock 0 14 5,
    rightBlock 0 19 4,
    rightBlock 0 23 3,
    rightBlock 0 26 3,
    rightBlock 0 29 2,
    rightBlock 0 31 2,
    rightBlock 0 33 2,
    rightBlock 0 35 2,
    rightBlock 0 37 2,
    rightBlock 0 39 2,
    rightBlock 0 41 2,
    rightBlock 0 43 2,
    rightBlock 0 45 1,
    rightBlock 0 46 1,
    rightBlock 0 47 1,
    rightBlock 0 48 1,
    rightBlock 0 49 1]

private theorem complete : blocks.flatten = activeRows secondRows 0 := by
  with_unfolding_all decide

theorem buckets_complete : grouped secondRows 1 0 firstThreeKeep = buckets50 := by
  rw [OrderedBuckets.grouped_eq_blocks secondRows 1 0 firstThreeKeep blocks complete]
  change blocks.foldl (fun seed rights => foldBlock 1 0 rights seed) [] = buckets50
  simp only [blocks, List.foldl_cons,
    step0, step7, step14, step19, step23, step26, step29, step31, step33, step35, step37, step39, step41, step43, step45, step46, step47, step48, step49, List.foldl_nil]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair10
