import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoIndexData
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoGather

/-! The small raw-coordinate index returns exactly the original archive row. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (ArchiveRow RawIndex secondRows)

private def indexedKeys : List (RawIndex × ℕ) := (secondRows.map ArchiveRow.index).zipIdx

private theorem axis_bound :
    indexedKeys.all (fun e => decide (-3 ≤ e.1.1 ∧ e.1.1 ≤ 3)) = true := by
  with_unfolding_all decide

private theorem refsAt_eq (x : ℤ) :
    refsAt x = indexedKeys.filter (fun ref => decide (ref.1.1 = x)) := by
  by_cases inside : -3 ≤ x ∧ x ≤ 3
  · have possible : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_unfolding_all decide
  · have n3 : x ≠ -3 := by omega
    have n2 : x ≠ -2 := by omega
    have n1 : x ≠ -1 := by omega
    have zero : x ≠ 0 := by omega
    have p1 : x ≠ 1 := by omega
    have p2 : x ≠ 2 := by omega
    have p3 : x ≠ 3 := by omega
    simp only [refsAt, n3, n2, n1, zero, p1, p2, p3, if_false]
    symm
    apply List.filter_eq_nil_iff.mpr
    intro item member hit
    have same : item.1.1 = x := of_decide_eq_true hit
    have bounds : -3 ≤ item.1.1 ∧ item.1.1 ≤ 3 :=
      of_decide_eq_true (List.all_eq_true.mp axis_bound item member)
    exact inside (same ▸ bounds)

/-- Search only the references in the requested first raw coordinate. -/
def findOriginal (m : RawIndex) : Option ArchiveRow :=
  ((refsAt m.1).find? fun ref => decide (ref.1 = m)).bind (fun ref => secondRows[ref.2]?)

theorem findOriginal_eq (m : RawIndex) :
    findOriginal m = secondRows.find? (fun row => decide (row.index = m)) := by
  rw [findOriginal, refsAt_eq, List.find?_filter]
  have condition : (fun ref : RawIndex × ℕ =>
      decide (decide (ref.1.1 = m.1) = true ∧ decide (ref.1 = m) = true)) =
      fun ref => decide (ref.1 = m) := by
    funext ref
    by_cases same : ref.1 = m <;> simp [same]
  rw [condition, indexedKeys]
  calc
    _ = (((secondRows.map ArchiveRow.index).zipIdx.find? (fun ref => decide (ref.1 = m))).map
        Prod.snd).bind (fun n => secondRows[n]?) := by
      rw [Option.bind_map]
      rfl
    _ = ((secondRows.map ArchiveRow.index).findIdx? (fun key => decide (key = m))).bind
        (fun n => secondRows[n]?) := by
      rw [List.findIdx?_eq_fst_find?_zipIdx]
    _ = _ := by
      rw [List.findIdx?_map, ← List.find?_eq_bind_findIdx?_getElem?]
      rfl

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
