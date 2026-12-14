import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneFold
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneData01
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneData10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOnePrices

/-! The cached table is shared by the independent fold proofs and price checks. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open ArchivedCorrection (secondRows)

def tables (p q : Fin 4) : List Tagged :=
  if p = 0 ∧ q = 1 then Pair01.buckets62
  else if p = 1 ∧ q = 0 then Pair10.buckets50
  else grouped secondRows p q firstThreeKeep

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
