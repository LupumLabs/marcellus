import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeData12
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeData21
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePrices
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (secondRows)

def tables (p q : Fin 4) : List Tagged :=
  if p = 1 ∧ q = 2 then buckets12
  else if p = 2 ∧ q = 1 then buckets21
  else grouped secondRows p q firstThreeKeep

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
