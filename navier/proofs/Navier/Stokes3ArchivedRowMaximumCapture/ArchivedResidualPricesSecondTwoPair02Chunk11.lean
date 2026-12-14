import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoInputs
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoData02

/-! One exact output chunk of the original ordered signed sum. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

set_option maxRecDepth 2048 in
theorem pair02_chunk11 :
    (keyChunk 176 16).all (bucketCheck 0 2 buckets02) = true := by
  decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
