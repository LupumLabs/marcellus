import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeTable

/-! One bounded batch of the original degree-three Q80 comparisons. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (secondRows)

private def priceSlice (offset : ℕ) : List PriceWord := (priceWords.drop offset).take 8

private theorem price_96 :
    (priceSlice 96).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_104 :
    (priceSlice 104).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

private theorem price_112 :
    (priceSlice 112).all (priceChecks secondRows tables 3) = true := by
  decide +kernel

theorem batch4_checked :
    ((priceWords.drop 96).take 24).all (priceChecks secondRows tables 3) = true := by
  have partition : (priceWords.drop 96).take 24 =
      priceSlice 96 ++ priceSlice 104 ++ priceSlice 112 := by decide +kernel
  rw [partition]
  simp [List.all_append, price_96, price_104, price_112]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
