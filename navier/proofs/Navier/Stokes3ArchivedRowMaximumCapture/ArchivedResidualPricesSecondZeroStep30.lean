import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroFold

/-! One bounded consecutive transition of the original second-slab degree-zero pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

set_option maxRecDepth 2048 in
theorem step30 : foldBlock (rightBlock 30 5) buckets30 = buckets35 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
