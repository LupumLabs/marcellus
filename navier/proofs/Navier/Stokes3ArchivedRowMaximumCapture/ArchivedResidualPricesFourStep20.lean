import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourFold

/-! Check one consecutive ten-row step of the exact degree-four bucket fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour

set_option maxRecDepth 2048 in
theorem step20 : foldRows (rightBlock 20) firstFourBuckets20 = firstFourBuckets30 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour
