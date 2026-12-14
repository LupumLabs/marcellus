import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneFold
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneData10

/-! One bounded consecutive transition of the selected original time-pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair10

set_option maxRecDepth 2048 in
theorem step41 : foldBlock 1 0 (rightBlock 0 41 2)
    buckets41 = buckets43 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.Pair10
