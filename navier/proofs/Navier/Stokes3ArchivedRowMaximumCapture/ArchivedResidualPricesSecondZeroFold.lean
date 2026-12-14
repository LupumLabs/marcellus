import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFold
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroData
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

open ArchivedCorrection (ArchiveRow secondRows)

def rightBlock (start count : ℕ) : List ArchiveRow :=
  ((activeRows secondRows 0).drop start).take count

abbrev foldBlock : List ArchiveRow → List Tagged → List Tagged :=
  OrderedBuckets.foldRows secondRows 0 0 firstThreeKeep

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
