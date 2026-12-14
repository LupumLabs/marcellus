import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeTable

/-! One bounded batch of the original degree-three Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_0 :
    (priceSlice 0).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_8 :
    (priceSlice 8).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_16 :
    (priceSlice 16).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

theorem batch0_checked :
    ((priceWords.drop 0).take 24).all (priceChecks secondRows tables 3) = true := by
  have partition : (priceWords.drop 0).take 24 =
      priceSlice 0 ++ priceSlice 8 ++ priceSlice 16 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_0, price_8, price_16]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
