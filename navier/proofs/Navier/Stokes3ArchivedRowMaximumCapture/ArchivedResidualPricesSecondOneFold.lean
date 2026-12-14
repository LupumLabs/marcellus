import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFold
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets

/-! The two ordered degree-one pairs share the verified second-archive block fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open ArchivedCorrection (ArchiveRow secondRows)

def rightBlock (q : Fin 4) (start count : ℕ) : List ArchiveRow :=
  ((activeRows secondRows q).drop start).take count

abbrev foldBlock (p q : Fin 4) : List ArchiveRow → List Tagged → List Tagged :=
  OrderedBuckets.foldRows secondRows p q firstThreeKeep

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
