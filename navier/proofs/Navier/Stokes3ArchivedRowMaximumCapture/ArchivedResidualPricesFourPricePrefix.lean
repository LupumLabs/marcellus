import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourBuckets

/-! Check the directed Q80 bounds for the prefix of the positive order-six catalogue. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
namespace FirstFour

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (firstRows)
open ArchivedContinuation (first)

private def priceSlice (start : ℕ) : List PriceWord :=
  (firstFourPriceWords.drop start).take 8

private theorem price_0 :
    (priceSlice 0).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_8 :
    (priceSlice 8).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_16 :
    (priceSlice 16).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_24 :
    (priceSlice 24).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_32 :
    (priceSlice 32).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_40 :
    (priceSlice 40).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_48 :
    (priceSlice 48).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_56 :
    (priceSlice 56).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_64 :
    (priceSlice 64).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_72 :
    (priceSlice 72).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_80 :
    (priceSlice 80).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_88 :
    (priceSlice 88).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

theorem prefix_checked :
    (firstFourPriceWords.take 96).all (priceChecks firstRows tables 4) = true := by
  have partition : firstFourPriceWords.take 96 =
      priceSlice 0 ++ priceSlice 8 ++ priceSlice 16 ++ priceSlice 24 ++
        priceSlice 32 ++ priceSlice 40 ++ priceSlice 48 ++ priceSlice 56 ++
        priceSlice 64 ++ priceSlice 72 ++ priceSlice 80 ++ priceSlice 88 := by decide
  rw [partition]
  simp [List.all_append,
    price_0, price_8, price_16, price_24,
    price_32, price_40, price_48, price_56,
    price_64, price_72, price_80, price_88]

end FirstFour
end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
