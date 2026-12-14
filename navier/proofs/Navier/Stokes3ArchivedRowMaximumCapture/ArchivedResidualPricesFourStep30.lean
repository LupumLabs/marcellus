import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourFold

/-! Check one consecutive ten-row step of the exact degree-four bucket fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour

set_option maxRecDepth 2048 in
theorem step30 : foldRows (rightBlock 30) firstFourBuckets30 = firstFourBuckets40 := by
  with_unfolding_all decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour
