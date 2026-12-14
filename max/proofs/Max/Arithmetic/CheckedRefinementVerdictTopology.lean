import Max.Arithmetic.CheckedRefinementVerdictInputs

/-! The machine topology has one compact index array per incidence side. Consecutive offsets
recover exactly the lists selected by the registered seam endpoints. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result
open CheckedRefinementAdjoint

set_option autoImplicit false

theorem edgesOf_repr (xs : List ℕ) (fit : xs.length ≤ Usize.max)
    (small : ∀ e ∈ xs, e ≤ UScalar.cMax .Usize) : (edgesOf xs).val.map UScalar.val = xs := by
  rw [edgesOf_val fit, List.map_map]
  conv_rhs => rw [← List.map_id xs]
  apply List.map_congr_left
  intro e he
  exact indexWord_val (small e he)

theorem trace_repr {S : System} (hS : Registered S) {p : ℕ} {P : Patch}
    (hP : S.patches[p]? = some P) : (edgesOf P.traceEdges).val.map UScalar.val = P.traceEdges := by
  apply edgesOf_repr _ (pointerBound _ ((hS.traceWidth hP).trans (by decide)))
  intro e he
  rw [hS.traceEdges p P hP] at he
  exact ((hS.edges P (List.mem_of_getElem? hP)).2 e (List.mem_filter.mp he).1).le.trans (by decide)

theorem seams_repr {S : System} (hS : Registered S) :
    (seamsOf S).val.map (fun s => s.edges.val.map UScalar.val) = S.seams.map Seam.edges := by
  rw [seamsOf_val hS, List.map_map]
  apply List.map_congr_left
  intro seam hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  have ends := hS.seamEndpoints j seam hj
  have left := ends.1.trans ends.2
  have he := hS.seamEdges j seam _ _ hj (List.getElem?_eq_getElem left) (List.getElem?_eq_getElem ends.2)
  change (edgesOf seam.edges).val.map UScalar.val = seam.edges
  apply edgesOf_repr
  · rw [he]
    exact (List.length_filter_le ..).trans (pointerBound _ ((hS.width (List.getElem_mem left)).trans (by decide)))
  · intro e hin
    rw [he] at hin
    exact ((hS.edges _ (List.getElem_mem left)).2 e (List.mem_filter.mp hin).1).le.trans (by decide)

theorem fields_repr {α : Type} (xs : List (Slice α)) (h : xs.length ≤ Usize.max) :
    (sliceOf (xs.map asVec)).val.map (fun r => r.val) = xs.map (fun r => r.val) := by
  rw [sliceOf_val (by simpa using h), List.map_map]
  rfl

theorem incidence_repr {S : System} (hS : Registered S) (inc : System → ℕ → List ℕ)
    (sub : ∀ p, (inc S p).Sublist (List.range S.seams.length)) (p : ℕ) :
    (edgesOf (inc S p)).val.map UScalar.val = inc S p := by
  apply edgesOf_repr
  · exact (sub p).length_le.trans (by simpa using seamBound hS)
  · intro s hs
    have lt := List.mem_range.mp ((sub p).subset hs)
    exact lt.le.trans (hS.seamCount.trans (by decide))

theorem incidence_slice {S : System} (hS : Registered S) (inc : System → ℕ → List ℕ)
    (sub : ∀ p, (inc S p).Sublist (List.range S.seams.length)) (p : Usize) (hp : p.val < S.patches.length) :
    let rows := incidenceRows S inc
    core.slice.index.SliceIndexRangeUsizeSlice.index
      ⟨indexWord (incidenceStart rows p.val), indexWord (incidenceStart rows (p.val + 1))⟩ (idsOf rows) =
        ok (edgesOf (inc S p.val)) := by
  dsimp only
  let rows := incidenceRows S inc
  have len : rows.length = S.patches.length := by simp [rows, incidenceRows]
  have hpatch := hS.patchCount.2
  have nBound : rows.length + 1 ≤ UScalar.cMax .Usize := by
    have : 65 ≤ UScalar.cMax .Usize := by decide
    omega
  have idsBound : rows.flatten.length ≤ UScalar.cMax .Usize := by
    apply (flatten_length_le (b := S.seams.length) rows ?_).trans
    · exact (Nat.mul_le_mul (len.le.trans hpatch) hS.seamCount).trans (by decide)
    · intro row mem
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
      simpa only [List.length_range] using (sub k).length_le
  have h := incidentAt_eq rows p (by omega) nBound idsBound
  obtain ⟨j, step, hj⟩ := nextIndex p hp (patchBound hS)
  rw [incidentAt, offset_read rows (by omega) (pointerBound _ nBound), bind_tc_ok, step, bind_tc_ok,
    offset_read rows (i := j) (by omega) (pointerBound _ nBound), bind_tc_ok, hj] at h
  simpa only [rows, incidenceRows, List.getElem_map, List.getElem_range] using h

end Max.CheckedRefinementVerdict
