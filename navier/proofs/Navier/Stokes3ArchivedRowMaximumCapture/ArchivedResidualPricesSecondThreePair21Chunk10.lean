import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoInputs
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeData21

/-! One exact output chunk of the original ordered signed sum. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open SecondTwo (keyChunk bucketCheck)

set_option maxRecDepth 2048 in
theorem pair21_chunk10 :
    (keyChunk 160 16).all (bucketCheck 2 1 buckets21) = true := by
  decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
