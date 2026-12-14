import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoInputs
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoData20

/-! One exact output chunk of the original ordered signed sum. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

set_option maxRecDepth 2048 in
theorem pair20_chunk11 :
    (keyChunk 176 16).all (bucketCheck 2 0 buckets20) = true := by
  decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
