import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoBridge
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneCatalogue
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets

/-! Exact coverage of degree-two table reads on the verified order-six catalogue. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open Navier.Stokes3Analytic.Reference.Supplier
open ArchivedCorrection (RawIndex secondRows)

set_option maxRecDepth 2048 in
private theorem same_keys : outputKeys = SecondOne.priceWords.map Prod.fst := by decide

theorem keys : outputKeys = positiveKeys 6 := same_keys.trans SecondOne.keys

theorem unique : outputKeys.Nodup := by
  rw [same_keys]
  exact SecondOne.unique

set_option maxRecDepth 2048 in
theorem total : (priceWords.map Prod.snd).sum = 2386019149236332775637664 := by decide

theorem positive_key {m : RawIndex} (h : m ∈ outputKeys) : firstThreeKeep m = true := by
  rw [keys] at h
  exact decide_eq_true (mem_rawModes.mp (mem_positiveKeys.mp h)).1

theorem read_eq_of_check {p q : Fin 4} {table : List Tagged} {m : RawIndex}
    (inside : m ∈ outputKeys) (checked : bucketCheck p q table m = true) :
    readBucket table m = readBucket (grouped secondRows p q firstThreeKeep) m :=
  (of_decide_eq_true checked).trans ((arithmetic_gather_eq p q m).trans
    (gatherIndex_eq_bucket ArchivedCaps.second_nodup_keys p q firstThreeKeep (positive_key inside)))

/-- Exact concatenation of the checked chunks accounts for every padded output key. -/
theorem read_eq_of_chunks {p q : Fin 4} {table : List Tagged} {size count : ℕ}
    (coverage : (List.range count).flatMap (fun j => keyChunk (j * size) size) = outputKeys)
    (checked : ∀ j : Fin count, (keyChunk (j.val * size) size).all (bucketCheck p q table) = true)
    {m : RawIndex} (inside : m ∈ outputKeys) :
    readBucket table m = readBucket (grouped secondRows p q firstThreeKeep) m := by
  have covered : m ∈ (List.range count).flatMap (fun j => keyChunk (j * size) size) := by
    rw [coverage]
    exact inside
  obtain ⟨j, bound, member⟩ := List.mem_flatMap.mp covered
  exact read_eq_of_check inside
    (List.all_eq_true.mp (checked ⟨j, List.mem_range.mp bound⟩) m member)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.read_eq_of_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.read_eq_of_chunks
