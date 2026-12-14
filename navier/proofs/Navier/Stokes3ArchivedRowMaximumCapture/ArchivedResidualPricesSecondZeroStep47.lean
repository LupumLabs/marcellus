import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroMidpoint

/-! One bounded consecutive transition of the original second-slab degree-zero pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

set_option maxRecDepth 2048 in
theorem step47 : foldBlock (rightBlock 47 3) buckets47 = buckets50 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
