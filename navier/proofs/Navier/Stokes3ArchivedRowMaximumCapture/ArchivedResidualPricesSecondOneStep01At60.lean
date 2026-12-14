import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneFold
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneData01

/-! One bounded consecutive transition of the selected original time-pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair01

set_option maxRecDepth 2048 in
theorem step60 : foldBlock 0 1 (rightBlock 1 60 2)
    buckets60 = buckets62 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair01
