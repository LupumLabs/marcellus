import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourTable

/-! One bounded batch of the original degree-four Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_48 :
    (priceSlice 48).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_56 :
    (priceSlice 56).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_64 :
    (priceSlice 64).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

theorem batch2_checked :
    ((priceWords.drop 48).take 24).all (priceChecks secondRows tables 4) = true := by
  have partition : (priceWords.drop 48).take 24 =
      priceSlice 48 ++ priceSlice 56 ++ priceSlice 64 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_48, price_56, price_64]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
