import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneTable

/-! Check directed degree-one price brackets for one ordered output batch. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_48 :
    (priceSlice 48).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_56 :
    (priceSlice 56).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_64 :
    (priceSlice 64).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_72 :
    (priceSlice 72).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_80 :
    (priceSlice 80).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_88 :
    (priceSlice 88).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

theorem batch1_checked : ((priceWords.drop 48).take 48).all (priceChecks secondRows tables 1) = true := by
  have partition : (priceWords.drop 48).take 48 =
      priceSlice 48 ++ priceSlice 56 ++ priceSlice 64 ++
      priceSlice 72 ++ priceSlice 80 ++ priceSlice 88 := by decide
  rw [partition]
  simp [List.all_append, price_48, price_56, price_64, price_72, price_80, price_88]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
