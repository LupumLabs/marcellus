import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourTable

/-! One bounded batch of the original degree-four Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_120 :
    (priceSlice 120).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_128 :
    (priceSlice 128).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_136 :
    (priceSlice 136).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

theorem batch5_checked :
    ((priceWords.drop 120).take 24).all (priceChecks secondRows tables 4) = true := by
  have partition : (priceWords.drop 120).take 24 =
      priceSlice 120 ++ priceSlice 128 ++ priceSlice 136 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_120, price_128, price_136]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
