import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourMidpoint

/-! Check five consecutive rows of the final exact bucket transition. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour

set_option maxRecDepth 2048 in
theorem step45 : foldRows (shortBlock 45) firstFourBuckets45 = firstFourBuckets50 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour
