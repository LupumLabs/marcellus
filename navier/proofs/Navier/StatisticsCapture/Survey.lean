import Navier.StatisticsCapture.Funs
import Navier.TraceCapture.Range

/-! The scalar scan hands the original words to the accumulator once,
in storage order. A face row appends to the preceding rows. -/

namespace Navier.StatisticsCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierStatisticsCapture
open Navier.ProbeCapture (cp)
open Navier.TraceCapture (cmp lower upper Extrema)

set_option autoImplicit false
noncomputable section
open scoped Classical

abbrev Row := Slice U64
abbrev Cursor := core.slice.iter.Iter U64

def collect : core.ops.function.FnMut (List U64) U64 Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun xs x => ok ((), xs ++ [x])⟩

theorem visit_row (xs : Row) (before : List U64) :
    kernel.visit_row cp collect xs before ⦃ ys => ys = before ++ xs.val ⦄ := by
  simp only [kernel.visit_row, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, kernel.visit_row_loop]
  apply loop.spec_decr_nat
    (measure := fun s : Cursor × List U64 => xs.val.length - s.1.i)
    (inv := fun s => s.1.slice = xs ∧ s.1.i ≤ xs.val.length ∧
      s.2 = before ++ xs.val.take s.1.i)
  · rintro ⟨⟨row, i⟩, acc⟩ ⟨same, bound, seen⟩
    dsimp only at same bound seen ⊢
    simp only [same, seen]
    by_cases live : i < xs.val.length
    · have size : i < xs.len.val := live
      simp! only [kernel.visit_row_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos size,
        collect, bind_tc_ok, show xs[i] = xs.val[i] from rfl, spec_ok]
      refine ⟨⟨trivial, live, ?_⟩, by omega⟩
      rw [List.take_succ_eq_append_getElem live, List.append_assoc]
      rfl
    · have stop : ¬ i < xs.len.val := live
      simp! only [kernel.visit_row_loop.body, core.slice.iter.IteratorSliceIter.next, dif_neg stop,
        bind_tc_ok, spec_ok, List.take_of_length_le (not_lt.mp live)]
  · exact ⟨rfl, Nat.zero_le _, by simp⟩

private theorem step (xs : Row) (i : ℕ) (live : i < xs.val.length)
    (seen : List U64) (lo hi : U64) :
    kernel.scan_scalar_loop.body cmp collect ⟨xs, i⟩ seen lo hi =
      ok (cont (⟨xs, i+1⟩, seen ++ [xs.val[i]], lower lo xs.val[i], upper hi xs.val[i])) := by
  have size : i < xs.len.val := live
  simp! only [kernel.scan_scalar_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos size,
    Navier.TraceCapture.cmp, bind_tc_ok, decide_eq_true_eq, lower, upper, collect, show xs[i] = xs.val[i] from rfl]
  split_ifs <;> first | rfl | contradiction

private theorem scan_loop (first : U64) (rest : Row) :
    kernel.scan_scalar_loop cmp collect ⟨rest, 0⟩ [first] first first ⦃ out =>
      out.1 = first :: rest.val ∧ Extrema out.1 out.2.1 out.2.2 ⦄ := by
  unfold kernel.scan_scalar_loop
  apply loop.spec_decr_nat
    (measure := fun s : Cursor × List U64 × U64 × U64 => rest.val.length - s.1.i)
    (inv := fun s => s.1.slice = rest ∧ s.1.i ≤ rest.val.length ∧
      s.2.1 = first :: rest.val.take s.1.i ∧ Extrema s.2.1 s.2.2.1 s.2.2.2)
  · rintro ⟨⟨xs, i⟩, acc, lo, hi⟩ ⟨same, bound, seen, limits⟩
    dsimp only at same bound seen limits ⊢
    simp only [same]
    by_cases live : i < rest.val.length
    · simp only [step rest i live, spec_ok]
      refine ⟨⟨trivial, live, ?_, limits.append _⟩, by omega⟩
      rw [seen, List.take_succ_eq_append_getElem live, List.cons_append]
    · have stop : ¬ i < rest.len.val := live
      simp! only [kernel.scan_scalar_loop.body, core.slice.iter.IteratorSliceIter.next, dif_neg stop,
        bind_tc_ok, spec_ok]
      rw [List.take_of_length_le (not_lt.mp live)] at seen
      exact ⟨seen, limits⟩
  · refine ⟨rfl, Nat.zero_le _, by simp, ?_⟩
    change Extrema [first] first first
    exact ⟨by simp, by simp, by simp⟩

theorem scan (first : U64) (rest : Row) :
    kernel.scan_scalar cp cmp collect first rest [] ⦃ result =>
      result.2 = first :: rest.val ∧ Extrema result.2 result.1.1 result.1.2 ⦄ := by
  obtain ⟨⟨xs, lo, hi⟩, run, same, bounds⟩ := spec_imp_exists (scan_loop first rest)
  have start : collect.call_mut [] first = ok ((), [first]) := rfl
  simp! only [kernel.scan_scalar, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    start, bind_tc_ok, run, spec_ok]
  exact ⟨same, bounds⟩

end

/-- info: 'Navier.StatisticsCapture.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scan

/-- info: 'Navier.StatisticsCapture.visit_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms visit_row

end Navier.StatisticsCapture
