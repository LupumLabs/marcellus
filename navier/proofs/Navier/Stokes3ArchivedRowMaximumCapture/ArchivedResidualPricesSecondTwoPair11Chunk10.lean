import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoInputs
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoData11

/-! One exact output chunk of the original ordered signed sum. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

set_option maxRecDepth 2048 in
theorem pair11_chunk10 :
    (keyChunk 160 16).all (bucketCheck 1 1 buckets11) = true := by
  decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
