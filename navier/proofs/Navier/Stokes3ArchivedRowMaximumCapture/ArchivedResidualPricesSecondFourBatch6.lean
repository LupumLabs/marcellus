import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourTable

/-! One bounded batch of the original degree-four Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_144 :
    (priceSlice 144).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_152 :
    (priceSlice 152).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

private theorem price_160 :
    (priceSlice 160).all (priceChecks secondRows tables 4) = true := by
  decide +kernel

theorem batch6_checked :
    ((priceWords.drop 144).take 24).all (priceChecks secondRows tables 4) = true := by
  have partition : (priceWords.drop 144).take 24 =
      priceSlice 144 ++ priceSlice 152 ++ priceSlice 160 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_144, price_152, price_160]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour
