import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePrices
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoChecks

/-! Exact degree-three price keys agree with the shared verified catalogue. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

set_option maxRecDepth 2048 in
theorem same_keys : priceWords.map Prod.fst = SecondTwo.outputKeys := by decide +kernel

theorem keys : priceWords.map Prod.fst = positiveKeys 6 := same_keys.trans SecondTwo.keys

theorem unique : (priceWords.map Prod.fst).Nodup := by
  rw [same_keys]
  exact SecondTwo.unique

set_option maxRecDepth 2048 in
theorem total : (priceWords.map Prod.snd).sum = 274195030532395620145011 := by decide +kernel

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
