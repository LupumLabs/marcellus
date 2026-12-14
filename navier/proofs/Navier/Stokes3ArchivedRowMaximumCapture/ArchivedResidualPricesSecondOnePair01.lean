import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At9
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At17
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At22
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At26
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At30
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At33
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At36
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At38
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At40
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At42
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At44
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At46
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At48
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At52
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At57
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneStep01At60

/-! Complete exact input-list coverage for a single ordered pair. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair01

open ArchivedCorrection (ArchiveRow secondRows)

private def blocks : List (List ArchiveRow) :=
  [rightBlock 1 0 9,
    rightBlock 1 9 8,
    rightBlock 1 17 5,
    rightBlock 1 22 4,
    rightBlock 1 26 4,
    rightBlock 1 30 3,
    rightBlock 1 33 3,
    rightBlock 1 36 2,
    rightBlock 1 38 2,
    rightBlock 1 40 2,
    rightBlock 1 42 2,
    rightBlock 1 44 2,
    rightBlock 1 46 2,
    rightBlock 1 48 4,
    rightBlock 1 52 5,
    rightBlock 1 57 3,
    rightBlock 1 60 2]

private theorem complete : blocks.flatten = activeRows secondRows 1 := by
  with_unfolding_all decide

theorem buckets_complete : grouped secondRows 0 1 firstThreeKeep = buckets62 := by
  rw [OrderedBuckets.grouped_eq_blocks secondRows 0 1 firstThreeKeep blocks complete]
  change blocks.foldl (fun seed rights => foldBlock 0 1 rights seed) [] = buckets62
  simp only [blocks, List.foldl_cons,
    step0, step9, step17, step22, step26, step30, step33, step36, step38, step40, step42, step44, step46, step48, step52, step57, step60, List.foldl_nil]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair01
