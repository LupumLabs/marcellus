import Navier.TraceCapture.Funs
import Navier.ProbeCapture.Weights

/-! The extrema scan visits each reading once. Both returned words come from
the window, including in the presence of ties. Times play no role in the range. -/

namespace Navier.TraceCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierTraceCapture
open Navier.ExactSumCapture (realValue)
open Navier.ProbeCapture (cp)

set_option autoImplicit false
noncomputable section
open scoped Classical

abbrev Samples := Slice (U64 × U64)
abbrev Iter := core.slice.iter.Iter (U64 × U64)

def cmp : core.cmp.PartialOrd U64 U64 :=
  { Navier.ProbeCapture.compare with lt := fun x y => ok (decide (realValue x < realValue y)) }

structure Extrema (xs : List U64) (lo hi : U64) : Prop where
  low : lo ∈ xs
  high : hi ∈ xs
  covers : ∀ x ∈ xs, realValue lo ≤ realValue x ∧ realValue x ≤ realValue hi

def lower (lo x : U64) := if realValue x < realValue lo then x else lo
def upper (hi x : U64) := if realValue hi < realValue x then x else hi

theorem Extrema.append {xs : List U64} {lo hi : U64} (h : Extrema xs lo hi) (v : U64) :
    Extrema (xs ++ [v]) (lower lo v) (upper hi v) := by
  constructor
  · unfold lower
    split <;> simp [h.low]
  · unfold upper
    split <;> simp [h.high]
  · intro y member
    have l : realValue (lower lo v) = min (realValue v) (realValue lo) := by
      unfold lower
      split
      · exact (min_eq_left (by order)).symm
      · exact (min_eq_right (by order)).symm
    have u : realValue (upper hi v) = max (realValue v) (realValue hi) := by
      unfold upper
      split
      · exact (max_eq_left (by order)).symm
      · exact (max_eq_right (by order)).symm
    rw [l, u]
    rcases List.mem_append.mp member with old | new
    · obtain ⟨a, b⟩ := h.covers y old
      exact ⟨(min_le_right _ _).trans a, b.trans (le_max_right _ _)⟩
    · rw [List.mem_singleton.mp new]
      exact ⟨min_le_left _ _, le_max_left _ _⟩

private theorem visit (xs : Samples) (i : ℕ) (live : i < xs.val.length) (lo hi : U64) :
    kernel.bounds_loop.body cmp ⟨xs, i⟩ lo hi =
      ok (cont (⟨xs, i+1⟩, lower lo xs.val[i].2, upper hi xs.val[i].2)) := by
  have size : i < xs.len.val := live
  simp! only [kernel.bounds_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos size,
    cmp, bind_tc_ok, decide_eq_true_eq, lower, upper, show xs[i] = xs.val[i] from rfl]
  split_ifs <;> first | rfl | contradiction

theorem bounds (first : U64) (rest : Samples) :
    kernel.bounds cp cmp first rest ⦃ p => Extrema (first :: rest.val.map Prod.snd) p.1 p.2 ⦄ := by
  simp only [kernel.bounds, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, kernel.bounds_loop]
  apply loop.spec_decr_nat
    (measure := fun s : Iter × U64 × U64 => rest.val.length - s.1.i)
    (inv := fun s => s.1.slice = rest ∧ s.1.i ≤ rest.val.length ∧
      Extrema (first :: (rest.val.take s.1.i).map Prod.snd) s.2.1 s.2.2)
  · rintro ⟨⟨xs, i⟩, lo, hi⟩ ⟨same, bound, before⟩
    dsimp only at same bound before ⊢
    simp only [same]
    by_cases live : i < rest.val.length
    · simp only [visit rest i live, spec_ok]
      refine ⟨⟨trivial, live, ?_⟩, by omega⟩
      rw [List.take_succ_eq_append_getElem live, List.map_append]
      exact before.append _
    · have stop : ¬i < rest.len.val := live
      simp! only [kernel.bounds_loop.body, core.slice.iter.IteratorSliceIter.next, dif_neg stop,
        bind_tc_ok, spec_ok]
      rwa [List.take_of_length_le (by omega)] at before
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    change Extrema [first] first first
    exact ⟨by simp, by simp, by simp⟩

end

/-- info: 'Navier.TraceCapture.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounds

end Navier.TraceCapture
