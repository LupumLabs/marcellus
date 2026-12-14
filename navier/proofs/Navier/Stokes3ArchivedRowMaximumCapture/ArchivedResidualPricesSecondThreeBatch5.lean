import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeTable

/-! One bounded batch of the original degree-three Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_120 :
    (priceSlice 120).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_128 :
    (priceSlice 128).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_136 :
    (priceSlice 136).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

theorem batch5_checked :
    ((priceWords.drop 120).take 24).all (priceChecks secondRows tables 3) = true := by
  have partition : (priceWords.drop 120).take 24 =
      priceSlice 120 ++ priceSlice 128 ++ priceSlice 136 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_120, price_128, price_136]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
