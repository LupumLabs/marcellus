import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourTable

/-! One bounded batch of the original degree-four Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_96 :
    (priceSlice 96).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_104 :
    (priceSlice 104).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_112 :
    (priceSlice 112).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

theorem batch4_checked :
    ((priceWords.drop 96).take 24).all (priceChecks secondRows tables 4) = true := by
  have partition : (priceWords.drop 96).take 24 =
      priceSlice 96 ++ priceSlice 104 ++ priceSlice 112 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_96, price_104, price_112]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
