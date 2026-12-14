import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourPricePrefix

/-! Check the directed Q80 bounds for the suffix of the positive order-six catalogue. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
namespace FirstFour

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (firstRows)
open ArchivedContinuation (first)

private def priceSlice (start : ℕ) : List PriceWord :=
  (firstFourPriceWords.drop start).take 8

private theorem price_96 :
    (priceSlice 96).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_104 :
    (priceSlice 104).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_112 :
    (priceSlice 112).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_120 :
    (priceSlice 120).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_128 :
    (priceSlice 128).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_136 :
    (priceSlice 136).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_144 :
    (priceSlice 144).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_152 :
    (priceSlice 152).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_160 :
    (priceSlice 160).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_168 :
    (priceSlice 168).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_176 :
    (priceSlice 176).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem price_184 :
    (priceSlice 184).all (priceChecks firstRows tables 4) = true := by
  with_unfolding_all decide

private theorem suffix_checked :
    (firstFourPriceWords.drop 96).all (priceChecks firstRows tables 4) = true := by
  have partition : firstFourPriceWords.drop 96 =
      priceSlice 96 ++ priceSlice 104 ++ priceSlice 112 ++ priceSlice 120 ++
        priceSlice 128 ++ priceSlice 136 ++ priceSlice 144 ++ priceSlice 152 ++
        priceSlice 160 ++ priceSlice 168 ++ priceSlice 176 ++ priceSlice 184 := by decide
  rw [partition]
  simp [List.all_append,
    price_96, price_104, price_112, price_120,
    price_128, price_136, price_144, price_152,
    price_160, price_168, price_176, price_184]

private theorem all_checked :
    firstFourPriceWords.all (priceChecks firstRows tables 4) = true := by
  rw [← List.take_append_drop 96 firstFourPriceWords, List.all_append, prefix_checked, suffix_checked]
  rfl

set_option maxRecDepth 4096 in
theorem keys : firstFourPriceWords.map Prod.fst = positiveKeys 6 := by
  with_unfolding_all decide

set_option maxRecDepth 2048 in
theorem unique : (firstFourPriceWords.map Prod.fst).Nodup := by decide

set_option maxRecDepth 2048 in
theorem total : (firstFourPriceWords.map Prod.snd).sum = 298528959631390099949676 := by decide

theorem row {entry : PriceWord} (member : entry ∈ firstFourPriceWords.toFinset) :
    ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff 4
      (frequency fixtureK entry.1.mode)‖ ≤ (q80 entry.2 : ℝ) := by
  have inList := List.mem_toFinset.mp member
  have key : entry.1 ∈ positiveKeys 6 := by
    rw [← keys]
    exact List.mem_map.mpr ⟨entry, inList, rfl⟩
  have included : firstThreeKeep entry.1 = true :=
    decide_eq_true (mem_rawModes.mp (mem_positiveKeys.mp key)).1
  rw [first_at, norm_smul, norm_character, one_mul]
  exact checked_price ArchivedCaps.first_nodup_keys firstThreeKeep tables_sound included
    (List.all_eq_true.mp all_checked entry inList)

end FirstFour
end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.FirstFour.row
