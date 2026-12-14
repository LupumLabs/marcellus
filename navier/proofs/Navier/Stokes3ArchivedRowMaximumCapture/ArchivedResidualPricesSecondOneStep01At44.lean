import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneFold
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneData01

/-! One bounded consecutive transition of the selected original time-pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair01

set_option maxRecDepth 2048 in
theorem step44 : foldBlock 0 1 (rightBlock 1 44 2)
    buckets44 = buckets46 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair01
