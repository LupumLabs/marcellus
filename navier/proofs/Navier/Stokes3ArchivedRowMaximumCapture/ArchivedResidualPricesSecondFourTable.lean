import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourData22
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPrices
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (secondRows)

def tables (p q : Fin 4) : List Tagged :=
  if p = 2 ∧ q = 2 then buckets22 else grouped secondRows p q firstThreeKeep

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
