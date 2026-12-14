import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroCatalogue
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroPricePrefix
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroPriceSuffix

/-! A selected price encloses the actual second-slab residual with the original forcing. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (secondRows)
open ArchivedContinuation (second)

private theorem prices_checked : priceWords.all (priceChecks secondRows tables 0) = true := by
  rw [← List.take_append_drop 96 priceWords, List.all_append, prefix_checked, suffix_checked]
  rfl

theorem row {entry : PriceWord} (member : entry ∈ priceWords.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff 0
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

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero.row
