import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourTable

/-! One bounded batch of the original degree-four Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_72 :
    (priceSlice 72).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_80 :
    (priceSlice 80).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_88 :
    (priceSlice 88).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

theorem batch3_checked :
    ((priceWords.drop 72).take 24).all (priceChecks secondRows tables 4) = true := by
  have partition : (priceWords.drop 72).take 24 =
      priceSlice 72 ++ priceSlice 80 ++ priceSlice 88 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_72, price_80, price_88]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
