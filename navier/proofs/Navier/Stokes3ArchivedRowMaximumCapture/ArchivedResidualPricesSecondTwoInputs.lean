import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoArchiveData
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoIndexData
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPrices

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

def outputKeys : List Arithmetic.Index := priceWords.map Prod.fst

def keyChunk (start count : Nat) : List Arithmetic.Index :=
  (outputKeys.drop start).take count

def bucketCheck (p q : Fin 4) (table : List Arithmetic.Bucket) (m : Arithmetic.Index) : Bool :=
  decide (Arithmetic.readBucket table m =
    Arithmetic.gather (Arithmetic.findByRef refsAt arithmeticRows) arithmeticRows p q m)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
