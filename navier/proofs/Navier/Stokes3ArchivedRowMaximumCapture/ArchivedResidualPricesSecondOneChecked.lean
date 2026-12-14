import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneBuckets
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneCatalogue
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneBatch0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneBatch1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneBatch2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneBatch3

/-! The cached degree-one prices bound the actual anchored second-slab coefficient. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (secondRows)
open ArchivedContinuation (second)

set_option maxRecDepth 2048 in
private theorem price_partition : priceWords =
    (priceWords.drop 0).take 48 ++ (priceWords.drop 48).take 48 ++
      (priceWords.drop 96).take 48 ++ (priceWords.drop 144).take 48 := by decide

private theorem prices_checked : priceWords.all (priceChecks secondRows tables 1) = true := by
  rw [price_partition]
  rw [List.all_append, List.all_append, List.all_append,
    batch0_checked, batch1_checked, batch2_checked, batch3_checked]
  rfl

theorem row {entry : PriceWord} (member : entry ∈ priceWords.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 1
      (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  have inList := List.mem_toFinset.mp member
  have key : entry.1 ∈ positiveKeys 6 := by
    rw [← keys]
    exact List.mem_map.mpr ⟨entry, inList, rfl⟩
  have included : firstThreeKeep entry.1 = true :=
    decide_eq_true (mem_rawModes.mp (mem_positiveKeys.mp key)).1
  rw [second_at, norm_smul, norm_character, one_mul]
  exact checked_price ArchivedCaps.second_nodup_keys firstThreeKeep tables_sound included
    (List.all_eq_true.mp prices_checked entry inList)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne.row
