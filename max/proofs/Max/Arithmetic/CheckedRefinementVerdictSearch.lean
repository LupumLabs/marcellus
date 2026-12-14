import Max.Generated.WhitneyVerdictSource
import Max.Arithmetic.CheckedRefinementAdjoint

/-! Correctness of the sorted edge lookup shared by the primal trace and adjoint reactions. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxWhitneyVerdictSource.patch_curl.chain.verdict (edge_index edge_index_loop)
open CheckedRefinementAdjoint (BinarySearch idxOf?_eq_binarySearch)

set_option autoImplicit false

private theorem edge_index_loop_spec (edges : Slice Usize) (edge left right : Usize)
    (sorted : (edges.val.map UScalar.val).Pairwise (· < ·))
    (bounds : left.val ≤ right.val ∧ right.val ≤ edges.length)
    (remaining : ∀ i (hi : i < edges.length), edges.val[i].val = edge.val →
      left.val ≤ i ∧ i < right.val) :
    ∃ r, edge_index_loop edges edge left right = ok r ∧
      BinarySearch (edges.val.map UScalar.val) edge.val (r.map UScalar.val) := by
  rw [edge_index_loop, loop.eq_1]
  by_cases inside : left.val < right.val
  · obtain ⟨span, hspan, span_val, -⟩ :=
      spec_imp_exists (Usize.sub_spec (x := right) (y := left) bounds.1)
    obtain ⟨half, hhalf, half_val⟩ :=
      spec_imp_exists (Usize.div_spec span (y := 2#usize) (by decide))
    change half.val = span.val / 2 at half_val
    have fits := edges.length_ineq
    change edges.length ≤ Usize.max at fits
    have mid_lt : left.val + half.val < right.val := by omega
    obtain ⟨mid, hmid, mid_val⟩ :=
      spec_imp_exists (Usize.add_spec (x := left) (y := half) (by omega))
    have hm : mid.val < edges.length := by omega
    obtain ⟨value, hvalue, value_eq⟩ :=
      spec_imp_exists (Slice.index_usize_spec edges mid hm)
    have sortedAt : ∀ i j (hi : i < edges.length) (hj : j < edges.length), i < j →
        edges.val[i].val < edges.val[j].val := by
      intro i j hi hj ij
      have lt := List.pairwise_iff_getElem.mp sorted i j (by simpa using hi) (by simpa using hj) ij
      rw [List.getElem_map, List.getElem_map] at lt
      exact lt
    simp only [edge_index_loop.body, UScalar.lt_equiv, inside, if_true, hspan, hhalf,
      hmid, hvalue, bind_tc_ok]
    split_ifs with smaller greater
    · obtain ⟨next, inc, next_val⟩ :=
        spec_imp_exists (Usize.add_spec (x := mid) (y := 1#usize) (by simp; omega))
      change next.val = mid.val + 1 at next_val
      obtain ⟨r, hr, spec⟩ :=
        edge_index_loop_spec edges edge next right sorted ⟨by omega, bounds.2⟩
          (fun i hi eq => by
            refine ⟨?_, (remaining i hi eq).2⟩
            by_cases less : i < mid.val
            · have := sortedAt i mid.val hi hm less
              rw [value_eq] at smaller
              omega
            · by_cases same : i = mid.val
              · subst i
                rw [value_eq, eq] at smaller
                omega
              · omega)
      exact ⟨r, by simpa only [inc, bind_tc_ok, edge_index_loop, edge_index_loop.body, UScalar.lt_equiv] using hr, spec⟩
    · obtain ⟨r, hr, spec⟩ :=
        edge_index_loop_spec edges edge left mid sorted ⟨by omega, by omega⟩
          (fun i hi eq => by
            refine ⟨(remaining i hi eq).1, ?_⟩
            by_cases more : mid.val < i
            · have := sortedAt mid.val i hm hi more
              rw [value_eq] at greater
              omega
            · by_cases same : i = mid.val
              · subst i
                rw [value_eq, eq] at greater
                omega
              · omega)
      exact ⟨r, by simpa only [bind_tc_ok, edge_index_loop, edge_index_loop.body, UScalar.lt_equiv] using hr, spec⟩
    · refine ⟨some mid, rfl, ⟨?_, by simp⟩⟩
      intro i hi
      simp only [Option.map_some, Option.some.injEq] at hi
      subst i
      have eq : value.val = edge.val := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hm]
      simp only [Option.map_some, ← value_eq, eq]
  · refine ⟨none, ?_, ⟨by simp, ?_⟩⟩
    · simp [edge_index_loop.body, UScalar.lt_equiv, inside]
    · intro _ mem
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
      have b : i < edges.length := by simpa using hi
      have range := remaining i b (by simpa only [List.getElem_map] using eq)
      omega
termination_by right.val - left.val
decreasing_by all_goals omega

/-- On strictly sorted edge words, the extracted lookup returns the unique edge index. -/
theorem edge_index_eq (edges : Slice Usize) (edge : Usize)
    (sorted : (edges.val.map UScalar.val).Pairwise (· < ·)) :
    ∃ r, edge_index edges edge = ok r ∧ (r.map UScalar.val) =
      (edges.val.map UScalar.val).idxOf? edge.val := by
  obtain ⟨r, ran, spec⟩ := edge_index_loop_spec edges edge 0#usize edges.len sorted
    ⟨by simp, by simp⟩ (fun _ hi _ => ⟨by simp, by simpa using hi⟩)
  exact ⟨r, ran, idxOf?_eq_binarySearch sorted spec⟩

end Max.CheckedRefinementVerdict

/-- info: 'Max.CheckedRefinementVerdict.edge_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.edge_index_eq
