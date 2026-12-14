import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneTable

/-! Check directed degree-one price brackets for one ordered output batch. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_144 :
    (priceSlice 144).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_152 :
    (priceSlice 152).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_160 :
    (priceSlice 160).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_168 :
    (priceSlice 168).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_176 :
    (priceSlice 176).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

private theorem price_184 :
    (priceSlice 184).all (priceChecks secondRows tables 1) = true := by
  with_unfolding_all decide

theorem batch3_checked : ((priceWords.drop 144).take 48).all (priceChecks secondRows tables 1) = true := by
  have partition : (priceWords.drop 144).take 48 =
      priceSlice 144 ++ priceSlice 152 ++ priceSlice 160 ++
      priceSlice 168 ++ priceSlice 176 ++ priceSlice 184 := by decide
  rw [partition]
  simp [List.all_append, price_144, price_152, price_160, price_168, price_176, price_184]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
