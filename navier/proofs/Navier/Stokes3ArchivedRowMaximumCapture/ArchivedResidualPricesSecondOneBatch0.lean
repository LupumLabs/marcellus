import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneTable

/-! Check directed degree-one price brackets for one ordered output batch. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_0 :
    (priceSlice 0).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_8 :
    (priceSlice 8).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_16 :
    (priceSlice 16).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_24 :
    (priceSlice 24).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_32 :
    (priceSlice 32).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_40 :
    (priceSlice 40).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

theorem batch0_checked : ((priceWords.drop 0).take 48).all (priceChecks secondRows tables 1) = true := by
  have partition : (priceWords.drop 0).take 48 =
      priceSlice 0 ++ priceSlice 8 ++ priceSlice 16 ++
      priceSlice 24 ++ priceSlice 32 ++ priceSlice 40 := by decide
  rw [partition]
  simp [List.all_append, price_0, price_8, price_16, price_24, price_32, price_40]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
