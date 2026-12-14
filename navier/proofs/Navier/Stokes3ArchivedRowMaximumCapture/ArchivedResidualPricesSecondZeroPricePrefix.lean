import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroBuckets

/-! Check the rational upper and lower-predecessor square comparisons for the prefix. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

open ArchivedCorrection (secondRows)

private def priceSlice (start : ℕ) : List PriceWord := (priceWords.drop start).take 8

private theorem price_0 :
    (priceSlice 0).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_8 :
    (priceSlice 8).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_16 :
    (priceSlice 16).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_24 :
    (priceSlice 24).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_32 :
    (priceSlice 32).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_40 :
    (priceSlice 40).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_48 :
    (priceSlice 48).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_56 :
    (priceSlice 56).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_64 :
    (priceSlice 64).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_72 :
    (priceSlice 72).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_80 :
    (priceSlice 80).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_88 :
    (priceSlice 88).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

theorem prefix_checked : (priceWords.take 96).all (priceChecks secondRows tables 0) = true := by
  have partition : priceWords.take 96 =
      priceSlice 0 ++ priceSlice 8 ++ priceSlice 16 ++ priceSlice 24 ++
        priceSlice 32 ++ priceSlice 40 ++ priceSlice 48 ++ priceSlice 56 ++
        priceSlice 64 ++ priceSlice 72 ++ priceSlice 80 ++ priceSlice 88 := by decide
  rw [partition]
  simp [List.all_append,
    price_0, price_8, price_16, price_24,
    price_32, price_40, price_48, price_56,
    price_64, price_72, price_80, price_88]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
