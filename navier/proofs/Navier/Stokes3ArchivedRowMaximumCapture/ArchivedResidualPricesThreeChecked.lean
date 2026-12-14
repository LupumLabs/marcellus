import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets

/-! The exact Q80 checks evaluate the pinned positive catalogue in short batches. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (firstRows)
open ArchivedContinuation (first)

private def priceSlice (start : ℕ) : List PriceWord :=
  (firstThreePriceWords.drop start).take 8

private theorem bucket_price_0 :
    (priceSlice 0).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_8 :
    (priceSlice 8).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_16 :
    (priceSlice 16).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_24 :
    (priceSlice 24).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_32 :
    (priceSlice 32).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_40 :
    (priceSlice 40).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_48 :
    (priceSlice 48).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_56 :
    (priceSlice 56).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_64 :
    (priceSlice 64).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_72 :
    (priceSlice 72).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_80 :
    (priceSlice 80).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_88 :
    (priceSlice 88).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_96 :
    (priceSlice 96).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_104 :
    (priceSlice 104).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem bucket_price_112 :
    (priceSlice 112).all (priceChecks firstRows firstThreeTables 3) = true := by
  with_unfolding_all decide

private theorem all_prices_checked :
    firstThreePriceWords.all (priceChecks firstRows firstThreeTables 3) = true := by
  have partition : firstThreePriceWords =
      priceSlice 0 ++ priceSlice 8 ++ priceSlice 16 ++ priceSlice 24 ++ priceSlice 32 ++
        priceSlice 40 ++ priceSlice 48 ++ priceSlice 56 ++ priceSlice 64 ++ priceSlice 72 ++
        priceSlice 80 ++ priceSlice 88 ++ priceSlice 96 ++ priceSlice 104 ++ priceSlice 112 := by decide
  rw [partition]
  simp [List.all_append, bucket_price_0, bucket_price_8, bucket_price_16, bucket_price_24,
    bucket_price_32, bucket_price_40, bucket_price_48, bucket_price_56, bucket_price_64,
    bucket_price_72, bucket_price_80, bucket_price_88, bucket_price_96, bucket_price_104, bucket_price_112]

set_option maxRecDepth 2048 in
theorem first_three_keys : firstThreePriceWords.map Prod.fst = positiveKeys 5 := by
  with_unfolding_all decide

theorem first_three_nodup : (firstThreePriceWords.map Prod.fst).Nodup := by decide

theorem first_three_total : (firstThreePriceWords.map Prod.snd).sum = 330769235480560537791989 := by decide

theorem first_three_row {entry : PriceWord} (member : entry ∈ firstThreePriceWords.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 3
      (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  have inList := List.mem_toFinset.mp member
  have key : entry.1 ∈ positiveKeys 5 := by
    rw [← first_three_keys]
    exact List.mem_map.mpr ⟨entry, inList, rfl⟩
  have included : firstThreeKeep entry.1 = true :=
    decide_eq_true (mem_rawModes.mp (mem_positiveKeys.mp key)).1
  rw [first_at, norm_smul, norm_character, one_mul]
  exact checked_price ArchivedCaps.first_nodup_keys firstThreeKeep first_three_tables_sound
    included (List.all_eq_true.mp all_prices_checked entry inList)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_three_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_three_row
