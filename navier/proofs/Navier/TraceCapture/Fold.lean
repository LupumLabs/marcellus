import Navier.TraceCapture.Range
import Navier.DragCapture.Reduction

/-! Each interval inside the requested window contributes two exact
products per endpoint. No interval crosses a window boundary. -/

namespace Navier.TraceCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierTraceCapture
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (negated negated_spec)
open Navier.SourceProofs.Word (exponent)
open Navier.ProbeCapture (cp)

set_option autoImplicit false
noncomputable section

abbrev Reading := U64 × U64

def products (scale high low : U64) : List Contribution :=
  [.pair scale high .Full, .pair scale (negated low) .Full]

def emit : core.ops.function.FnMut (List Contribution) (U64 × U64 × U64) Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun xs (v, t, s) => ok ((), xs ++ products v t s)⟩

theorem difference (v t s : U64) (xs : List Contribution) :
    emit.call_mut xs (v, t, s) = ok ((), xs ++ products v t s) ∧
    NavierDragCapture.kernel.difference_products Navier.DragCapture.cp Navier.DragCapture.neg
      Navier.DragCapture.pair v t s xs = ok (xs ++ products v t s) :=
  ⟨rfl, Navier.DragCapture.difference_spec v t s xs⟩

def terms (p : Reading) : List Reading → List Contribution
  | [] => []
  | q :: qs => products p.2 q.1 p.1 ++ products q.2 q.1 p.1 ++ terms q qs

theorem trapezoids (p : Reading) (rest : Samples) :
    kernel.trapezoids cp emit p rest [] ⦃ ys => ys = terms p rest.val ⦄ := by
  simp only [kernel.trapezoids, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, kernel.trapezoids_loop]
  apply loop.spec_decr_nat
    (measure := fun s : Iter × Reading × List Contribution => rest.val.length - s.1.i)
    (inv := fun s => s.1.slice = rest ∧ s.1.i ≤ rest.val.length ∧
      s.2.2 ++ terms s.2.1 (rest.val.drop s.1.i) = terms p rest.val)
  · rintro ⟨⟨xs, i⟩, prev, acc⟩ ⟨same, bound, before⟩
    dsimp only at same bound before ⊢
    simp only [same]
    by_cases live : i < rest.val.length
    · have size : i < rest.len.val := live
      simp! only [kernel.trapezoids_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos size,
        bind_tc_ok, emit, show rest[i] = rest.val[i] from rfl, spec_ok]
      refine ⟨⟨trivial, live, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons live, terms] at before
      simp only [List.append_assoc] at before ⊢
      exact before
    · have stop : ¬i < rest.len.val := live
      simp! only [kernel.trapezoids_loop.body, core.slice.iter.IteratorSliceIter.next, dif_neg stop,
        bind_tc_ok, spec_ok]
      simpa only [List.drop_eq_nil_of_le (not_lt.mp live), terms, List.append_nil] using before
  · exact ⟨rfl, Nat.zero_le _, by simp⟩

def finiteReading (p : Reading) := exponent p.1 < 2047 ∧ exponent p.2 < 2047

def width (p q : Reading) := realValue q.1 - realValue p.1

def twiceArea (p : Reading) : List Reading → ℝ
  | [] => 0
  | q :: qs => width p q * (realValue p.2 + realValue q.2) + twiceArea q qs

theorem intervals (p : Reading) (rest : List Reading)
    (finite : ∀ r ∈ p :: rest, finiteReading r) :
    Navier.DragCapture.finite (terms p rest) ∧
      (terms p rest).length = 4 * rest.length ∧
      ((terms p rest).map Contribution.real).sum = twiceArea p rest := by
  induction rest generalizing p with
  | nil => simp [Navier.DragCapture.finite, terms, twiceArea]
  | cons q qs ih =>
    obtain ⟨fp, vp⟩ := finite p (by simp)
    obtain ⟨fq, vq⟩ := finite q (by simp)
    obtain ⟨valid, size, eq⟩ := ih q fun r h => finite r (List.mem_cons_of_mem _ h)
    obtain ⟨neg, val⟩ := negated_spec p.1
    rw [terms, twiceArea]
    refine ⟨?_, ?_, ?_⟩
    · simp [products, Navier.DragCapture.finite, Contribution.finite, neg, fp, vp, fq, vq] at valid ⊢
      exact valid
    · simp [products, size]; omega
    · simp only [List.map_append, List.sum_append, eq]
      simp [products, Contribution.real, discount, val, width]
      ring

end
/-- info: 'Navier.TraceCapture.trapezoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trapezoids

/-- info: 'Navier.TraceCapture.intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervals

end Navier.TraceCapture
