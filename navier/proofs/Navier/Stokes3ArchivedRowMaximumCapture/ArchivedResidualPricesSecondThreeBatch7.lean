import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeTable

/-! One bounded batch of the original degree-three Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_168 :
    (priceSlice 168).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_176 :
    (priceSlice 176).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_184 :
    (priceSlice 184).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

theorem batch7_checked :
    ((priceWords.drop 168).take 24).all (priceChecks secondRows tables 3) = true := by
  have partition : (priceWords.drop 168).take 24 =
      priceSlice 168 ++ priceSlice 176 ++ priceSlice 184 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_168, price_176, price_184]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
