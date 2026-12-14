import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoRead
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoBatch0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoBatch1
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoBatch2
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoBatch3

/-! Each directed Q80 price bounds the original signed second-slab degree-two coefficient. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (secondRows)
open ArchivedContinuation (second)

set_option maxRecDepth 2048 in
private theorem price_partition : priceWords =
    (priceWords.drop 0).take 48 ++ (priceWords.drop 48).take 48 ++
      (priceWords.drop 96).take 48 ++ (priceWords.drop 144).take 48 := by decide +kernel

private theorem prices_checked : priceWords.all (priceChecks secondRows tables 2) = true := by
  rw [price_partition]
  rw [List.all_append, List.all_append, List.all_append,
    batch0_checked, batch1_checked, batch2_checked, batch3_checked]
  rfl

theorem row {entry : PriceWord} (member : entry ∈ priceWords.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 2
      (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  have inList := List.mem_toFinset.mp member
  have key : entry.1 ∈ outputKeys := List.mem_map.mpr ⟨entry, inList, rfl⟩
  rw [second_at, norm_smul, norm_character, one_mul]
  exact checked_price_of_reads ArchivedCaps.second_nodup_keys firstThreeKeep (positive_key key)
    (reads_sound key) (List.all_eq_true.mp prices_checked entry inList)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.row
