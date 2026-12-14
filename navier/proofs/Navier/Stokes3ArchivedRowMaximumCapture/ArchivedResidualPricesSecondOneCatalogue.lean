import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOnePrices
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroCatalogue

/-! The second slab reuses its previously verified complete order-six catalogue. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

set_option maxRecDepth 2048 in
private theorem same_keys : priceWords.map Prod.fst = SecondZero.priceWords.map Prod.fst := by decide

theorem keys : priceWords.map Prod.fst = positiveKeys 6 :=
  same_keys.trans SecondZero.keys

theorem unique : (priceWords.map Prod.fst).Nodup := by
  rw [same_keys]
  exact SecondZero.unique

set_option maxRecDepth 2048 in
theorem total : (priceWords.map Prod.snd).sum = 19044901059836910356329 := by decide

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
