import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourTable

/-! One bounded batch of the original degree-four Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_0 :
    (priceSlice 0).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_8 :
    (priceSlice 8).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_16 :
    (priceSlice 16).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

theorem batch0_checked :
    ((priceWords.drop 0).take 24).all (priceChecks secondRows tables 4) = true := by
  have partition : (priceWords.drop 0).take 24 =
      priceSlice 0 ++ priceSlice 8 ++ priceSlice 16 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_0, price_8, price_16]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
