import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroFold

/-! One bounded consecutive transition of the original second-slab degree-zero pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

set_option maxRecDepth 2048 in
theorem step20 : foldBlock (rightBlock 20 10) buckets20 = buckets30 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
