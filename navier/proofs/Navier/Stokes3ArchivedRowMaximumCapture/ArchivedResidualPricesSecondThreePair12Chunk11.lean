import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoInputs
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeData12

/-! One exact output chunk of the original ordered signed sum. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open SecondTwo (keyChunk bucketCheck)

set_option maxRecDepth 2048 in
theorem pair12_chunk11 :
    (keyChunk 176 16).all (bucketCheck 1 2 buckets12) = true := by
  decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
