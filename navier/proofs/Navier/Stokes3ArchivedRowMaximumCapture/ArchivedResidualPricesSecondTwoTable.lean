import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoInputs
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoData02
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoData11
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoData20
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (secondRows)

def tables (p q : Fin 4) : List Tagged :=
  if p = 0 ∧ q = 2 then buckets02
  else if p = 1 ∧ q = 1 then buckets11
  else if p = 2 ∧ q = 0 then buckets20
  else grouped secondRows p q firstThreeKeep

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
