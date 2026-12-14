import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourPair22
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourTable
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourCatalogue
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch3
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch4
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch5
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch6
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondFourBatch7

/-! Directed Q80 prices enclose the original signed degree-four residual. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (RawIndex secondRows)
open ArchivedContinuation (second)

private theorem reads_sound {m : RawIndex} (inside : m ∈ SecondTwo.outputKeys) (p q : Fin 4) :
    readBucket (tables p q) m = readBucket (grouped secondRows p q firstThreeKeep) m := by
  by_cases both : p = 2 ∧ q = 2
  · rw [tables, if_pos both, both.1, both.2]
    exact pair22_complete inside
  · rw [tables, if_neg both]

set_option maxRecDepth 2048 in
private theorem price_partition : priceWords =
    (priceWords.drop 0).take 24 ++ (priceWords.drop 24).take 24 ++
      (priceWords.drop 48).take 24 ++ (priceWords.drop 72).take 24 ++
      (priceWords.drop 96).take 24 ++ (priceWords.drop 120).take 24 ++
      (priceWords.drop 144).take 24 ++ (priceWords.drop 168).take 24 := by decide +kernel

private theorem prices_checked : priceWords.all (priceChecks secondRows tables 4) = true := by
  rw [price_partition]
  rw [List.all_append, List.all_append, List.all_append, List.all_append,
    List.all_append, List.all_append, List.all_append,
    batch0_checked, batch1_checked, batch2_checked, batch3_checked,
    batch4_checked, batch5_checked, batch6_checked, batch7_checked]
  rfl

theorem row {entry : PriceWord} (member : entry ∈ priceWords.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 4
      (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  have inList := List.mem_toFinset.mp member
  have key : entry.1 ∈ SecondTwo.outputKeys := by
    rw [← same_keys]
    exact List.mem_map.mpr ⟨entry, inList, rfl⟩
  rw [second_at, norm_smul, norm_character, one_mul]
  exact checked_price_of_reads ArchivedCaps.second_nodup_keys firstThreeKeep (SecondTwo.positive_key key)
    (reads_sound key) (List.all_eq_true.mp prices_checked entry inList)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondFour.row
