import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneTable

/-! Check directed degree-one price brackets for one ordered output batch. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_96 :
    (priceSlice 96).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_104 :
    (priceSlice 104).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_112 :
    (priceSlice 112).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_120 :
    (priceSlice 120).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_128 :
    (priceSlice 128).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_136 :
    (priceSlice 136).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

theorem batch2_checked : ((priceWords.drop 96).take 48).all (priceChecks secondRows tables 1) = true := by
  have partition : (priceWords.drop 96).take 48 =
      priceSlice 96 ++ priceSlice 104 ++ priceSlice 112 ++
      priceSlice 120 ++ priceSlice 128 ++ priceSlice 136 := by decide
  rw [partition]
  simp [List.all_append, price_96, price_104, price_112, price_120, price_128, price_136]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
