import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroData

/-! The complete padded order-six catalogue and price sum are checked independently. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

set_option maxRecDepth 4096 in
theorem keys : priceWords.map Prod.fst = positiveKeys 6 := by with_unfolding_all decide

set_option maxRecDepth 2048 in
theorem unique : (priceWords.map Prod.fst).Nodup := by decide

set_option maxRecDepth 2048 in
theorem total : (priceWords.map Prod.snd).sum = 339264065133060314520 := by decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
