import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeTable

/-! One bounded batch of the original degree-three Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_24 :
    (priceSlice 24).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_32 :
    (priceSlice 32).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_40 :
    (priceSlice 40).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

theorem batch1_checked :
    ((priceWords.drop 24).take 24).all (priceChecks secondRows tables 3) = true := by
  have partition : (priceWords.drop 24).take 24 =
      priceSlice 24 ++ priceSlice 32 ++ priceSlice 40 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_24, price_32, price_40]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
