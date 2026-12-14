import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPrices
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks

/-! Exact price keys and sum for the final power of the archived residual. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

set_option maxRecDepth 2048 in
theorem same_keys : priceWords.map Prod.fst = SecondTwo.outputKeys := by decide +kernel

theorem keys : priceWords.map Prod.fst = positiveKeys 6 := same_keys.trans SecondTwo.keys

theorem unique : (priceWords.map Prod.fst).Nodup := by
  rw [same_keys]
  exact SecondTwo.unique

set_option maxRecDepth 2048 in
theorem total : (priceWords.map Prod.snd).sum = 232670916783834480494217 := by decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
