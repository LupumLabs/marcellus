import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroBuckets

/-! Check the rational upper and lower-predecessor square comparisons for the suffix. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

open ArchivedCorrection (secondRows)

private def priceSlice (start : ℕ) : List PriceWord := (priceWords.drop start).take 8

private theorem price_96 :
    (priceSlice 96).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_104 :
    (priceSlice 104).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_112 :
    (priceSlice 112).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_120 :
    (priceSlice 120).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_128 :
    (priceSlice 128).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_136 :
    (priceSlice 136).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_144 :
    (priceSlice 144).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_152 :
    (priceSlice 152).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_160 :
    (priceSlice 160).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_168 :
    (priceSlice 168).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_176 :
    (priceSlice 176).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

private theorem price_184 :
    (priceSlice 184).all (priceChecks secondRows tables 0) = true := by
  with_unfolding_all decide

theorem suffix_checked : (priceWords.drop 96).all (priceChecks secondRows tables 0) = true := by
  have partition : priceWords.drop 96 =
      priceSlice 96 ++ priceSlice 104 ++ priceSlice 112 ++ priceSlice 120 ++
        priceSlice 128 ++ priceSlice 136 ++ priceSlice 144 ++ priceSlice 152 ++
        priceSlice 160 ++ priceSlice 168 ++ priceSlice 176 ++ priceSlice 184 := by decide
  rw [partition]
  simp [List.all_append,
    price_96, price_104, price_112, price_120,
    price_128, price_136, price_144, price_152,
    price_160, price_168, price_176, price_184]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
