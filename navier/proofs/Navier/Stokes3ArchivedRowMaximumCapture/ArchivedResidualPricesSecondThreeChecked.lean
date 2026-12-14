import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeRead
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeCatalogue
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeBatch7

/-! Directed Q80 prices enclose the original signed degree-three residual. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (secondRows)
open ArchivedContinuation (second)

set_option maxRecDepth 2048 in
private theorem price_partition : priceWords =
    (priceWords.drop 0).take 24 ++ (priceWords.drop 24).take 24 ++
      (priceWords.drop 48).take 24 ++ (priceWords.drop 72).take 24 ++
      (priceWords.drop 96).take 24 ++ (priceWords.drop 120).take 24 ++
      (priceWords.drop 144).take 24 ++ (priceWords.drop 168).take 24 := by decide +kernel

private theorem prices_checked : priceWords.all (priceChecks secondRows tables 3) = true := by
  rw [price_partition]
  rw [List.all_append, List.all_append, List.all_append, List.all_append,
    List.all_append, List.all_append, List.all_append,
    batch0_checked, batch1_checked, batch2_checked, batch3_checked,
    batch4_checked, batch5_checked, batch6_checked, batch7_checked]
  rfl

theorem row {entry : PriceWord} (member : entry ∈ priceWords.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 3
      (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  have inList := List.mem_toFinset.mp member
  have key : entry.1 ∈ SecondTwo.outputKeys := by
    rw [← same_keys]
    exact List.mem_map.mpr ⟨entry, inList, rfl⟩
  rw [second_at, norm_smul, norm_character, one_mul]
  exact checked_price_of_reads ArchivedCaps.second_nodup_keys firstThreeKeep (SecondTwo.positive_key key)
    (reads_sound key) (List.all_eq_true.mp prices_checked entry inList)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree.row
