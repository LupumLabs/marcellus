import Navier.FrozenTraceReplay.Summary
import Navier.FrozenTraceReplay.WindowReplay

/-! The charged bracket supplies both coordinates for a stop inside a frozen window. -/

namespace Navier.FrozenTraceReplay

open FrozenTrace

set_option autoImplicit false
set_option warningAsError true

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The chronological scan visits the actual replay row at each bracket position. -/
theorem frozen_anchor_visit_at {ι : Type*} [Fintype ι] {tolerance : K}
    (cap : 0 ≤ tolerance) (start : Prefix K ι) (stages : List (Stage K ι))
    (position : Fin (stages.length + 1)) :
    ∃ visit ∈ chronologicalAnchors tolerance start.affineRow (chargedEdges start stages),
      visit.traceIndex = position.val ∧
      visit.trace = (start.after (stages.take position)).affineRow := by
  let edges := chargedEdges start stages
  have indexed : position.val ∈
      (chronologicalAnchors tolerance start.affineRow edges).map AnchorAssignment.traceIndex := by
    rw [chronologicalAnchors_indices, chargedEdges_length]
    exact List.mem_range.mpr position.isLt
  obtain ⟨visit, visited, index⟩ := List.mem_map.mp indexed
  obtain ⟨_, before, path, later, split, _, visitIndex, anchorTrace, visitTrace, _⟩ :=
    chronologicalAnchors_path cap visited
  have visitPrefix : edges.take position = before ++ path := by
    rw [← index, visitIndex, split, List.take_append_of_le_length le_rfl, List.take_length]
  refine ⟨visit, visited, index, ?_⟩
  rw [visitTrace, anchorTrace, ← traceAfter_append, ← visitPrefix, chargedEdges_take,
    traceAfter_chargedEdges]

/-- The scan assignments at the two boundaries of a full window give one pair of
selected coordinates for every stop in that window. The replayed partial row is the
interpolation of the boundary rows, including the contributions of all known forcing. -/
theorem certify_frozen_partial_summary {N : ℕ} {tolerance : K} (cap : 0 ≤ tolerance)
    (bracketStart : Prefix K (WindowReplay.Interior N))
    (earlier later : List (Stage K (WindowReplay.Interior N)))
    (d q m ℓ residual : ℕ → K) (lam ratio h offset : K)
    (cert : Substochastic (WindowReplay.matrix N d q m lam h))
    (same : (bracketStart.after earlier).observation = ⟨WindowReplay.restrict N ℓ, offset⟩) :
    let full := WindowReplay.stage N d q m ℓ residual lam ratio h offset cert
    let edges := chargedEdges bracketStart (earlier ++ full :: later)
    let visits := chronologicalAnchors tolerance bracketStart.affineRow edges
    let selected := selectedAnchors tolerance bracketStart.affineRow edges
    let basis := anchorBasis tolerance bracketStart.affineRow edges
    ∃ startVisit ∈ visits, ∃ finishVisit ∈ visits,
      startVisit.traceIndex = earlier.length ∧ finishVisit.traceIndex = earlier.length + 1 ∧
      ∃ startIndex finishIndex : Fin selected.length,
        (selected.get startIndex).traceIndex = startVisit.anchorIndex ∧
        (selected.get finishIndex).traceIndex = finishVisit.anchorIndex ∧
        ∀ (fraction : K) (lo : 0 ≤ fraction) (hi : fraction ≤ 1),
          let partialStage := WindowReplay.stage N d q m ℓ residual lam ratio (fraction * h) offset
            (WindowReplay.substochastic_partial N d q m lam h fraction cert lo hi)
          let actual := ((bracketStart.after earlier).advance partialStage).affineRow
          actual = startVisit.trace.interpolate finishVisit.trace fraction ∧
          ∀ input : WindowReplay.Interior N → K, (∀ i, |input i| ≤ 1) →
            let measurements := anchorMeasurements basis input
            |actual.eval input - interpolateAnchorReadout measurements
              startIndex finishIndex fraction actual.offset| ≤ tolerance := by
  dsimp only
  let full := WindowReplay.stage N d q m ℓ residual lam ratio h offset cert
  let stages := earlier ++ full :: later
  let current := bracketStart.after earlier
  have nextInBracket : earlier.length + 1 < stages.length + 1 := by
    simp only [stages, List.length_append, List.length_cons]
    omega
  obtain ⟨startVisit, startVisited, startPosition, startTrace⟩ :=
    frozen_anchor_visit_at cap bracketStart stages
      ⟨earlier.length, (Nat.lt_succ_self _).trans nextInBracket⟩
  obtain ⟨finishVisit, finishVisited, finishPosition, finishTrace⟩ :=
    frozen_anchor_visit_at cap bracketStart stages ⟨earlier.length + 1, nextInBracket⟩
  have startTake : stages.take earlier.length = earlier := by
    change (earlier ++ full :: later).take earlier.length = earlier
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  have finishTake : stages.take (earlier.length + 1) = earlier ++ [full] := by
    rw [show stages = (earlier ++ [full]) ++ later by simp [stages],
      show earlier.length + 1 = (earlier ++ [full]).length by simp,
      List.take_append_of_le_length le_rfl, List.take_length]
  have startRow : startVisit.trace = current.affineRow := by
    simpa only [startTake] using startTrace
  have finishRow : finishVisit.trace = (current.advance full).affineRow := by
    simpa only [finishTake, Prefix.after_append, Prefix.after] using finishTrace
  obtain ⟨startIndex, finishIndex, startOrigin, finishOrigin, interpolateBound⟩ :=
    chronologicalAnchors_interpolate_readout cap (chargedEdges_bound bracketStart stages)
      startVisited finishVisited
  refine ⟨startVisit, startVisited, finishVisit, finishVisited, startPosition, finishPosition,
    startIndex, finishIndex, startOrigin, finishOrigin, ?_⟩
  intro fraction lo hi
  have partialRow := WindowReplay.prefix_partial N d q m ℓ residual lam ratio h fraction offset
    cert lo hi current same
  rw [← startRow, ← finishRow] at partialRow
  refine ⟨partialRow, ?_⟩
  rw [partialRow]
  exact interpolateBound fraction lo hi

end Navier.FrozenTraceReplay
