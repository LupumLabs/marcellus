import Navier.DragCapture.Funs
import Navier.ExactSumCapture.FaceTerms

/-! The sparse loops index only held faces and emit two products per visit. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierDragCapture kernel
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (negated)

set_option autoImplicit false
noncomputable section

abbrev Face := Held U64
abbrev Iter := core.slice.iter.Iter Face

def inside (xs : Slice Face) (field : Slice U64) : Prop :=
  ∀ f ∈ xs.val, f.«at».val < field.val.length

def speed (field : Slice U64) (f : Face) := field.val[f.«at».val]!

theorem read_speed {xs : Slice Face} {field : Slice U64} (h : inside xs field)
    {i : ℕ} (hi : i < xs.val.length) :
    Slice.index_usize field xs.val[i].«at» = ok (speed field xs.val[i]) := by
  have valid := h _ (List.getElem_mem hi)
  obtain ⟨v, call, rfl⟩ := spec_imp_exists (Slice.index_usize_spec field _ valid)
  simpa only [speed, getElem!_pos field.val xs.val[i].«at».val valid] using call

/-- The callback state is threaded through the entire slice in storage order. -/
theorem scan {A : Type} (xs : Slice Face) (start : A) (step : A → Face → A)
    (body : Iter → A → Result (ControlFlow (Iter × A) A))
    (active : ∀ i, ∀ hi : i < xs.val.length, ∀ acc, body ⟨xs, i⟩ acc =
      ok (cont (⟨xs, i+1⟩, step acc xs.val[i])))
    (finished : ∀ i, xs.val.length ≤ i → ∀ acc, body ⟨xs, i⟩ acc = ok (done acc)) :
    loop (fun (it, a) => body it a) (⟨xs, 0⟩, start) ⦃ y =>
      y = xs.val.foldl step start ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun s : Iter × A => xs.val.length - s.1.i)
    (inv := fun s => s.1.slice = xs ∧ s.1.i ≤ xs.val.length ∧
      s.2 = (xs.val.take s.1.i).foldl step start)
  · rintro ⟨⟨slice, i⟩, acc⟩ ⟨same, bound, before⟩
    dsimp only at same bound before ⊢
    simp only [same]
    by_cases live : i < xs.val.length
    · simp only [active i live, spec_ok]
      refine ⟨⟨trivial, live, ?_⟩, by omega⟩
      rw [List.take_succ_eq_append_getElem live, List.foldl_append, before]
      rfl
    · simp only [finished i (by omega), spec_ok]
      rwa [List.take_of_length_le (by omega)] at before
  · exact ⟨rfl, Nat.zero_le _, rfl⟩

def cp : core.marker.Copy U64 := ⟨{ clone := ok }⟩

def neg : core.ops.arith.Neg U64 U64 := ⟨fun x => ok (negated x)⟩

def record {A : Type} (term : A → Contribution) :
    core.ops.function.FnMut (List Contribution) A Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun xs a => ok ((), xs ++ [term a])⟩

def pair := record fun (k, v) => Contribution.pair k v .Full
def triple := record fun (k, v, u) => Contribution.triple k v u

def force (field : Slice U64) (f : Face) : List Contribution :=
  [.pair f.rate (speed field f) .Full, .pair f.rate (negated f.velocity) .Full]

def power (field : Slice U64) (f : Face) : List Contribution :=
  let u := speed field f
  [.triple f.rate f.velocity u, .triple f.rate (negated u) u]

theorem difference_spec (rate high low : U64) (seed : List Contribution) :
    difference_products cp neg pair rate high low seed =
      ok (seed ++ [.pair rate high .Full, .pair rate (negated low) .Full]) := by
  simp [difference_products, pair, record, neg, List.append_assoc]

private theorem flat {A B : Type} (emit : A → List B) (seed : List B) (xs : List A) :
    xs.foldl (fun a x => a ++ emit x) seed = seed ++ xs.flatMap emit := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih => simp [ih]

variable {xs : Slice Face} {field : Slice U64} (h : inside xs field)
include h

theorem force_spec (seed : List Contribution) :
    drag_force cp neg pair xs field seed ⦃ y => y = seed ++ xs.val.flatMap (force field) ⦄ := by
  simp only [drag_force, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, drag_force_loop, ← flat]
  apply scan xs seed _ (drag_force_loop.body cp neg pair field)
  · intro i hi acc
    have call := read_speed h hi
    have live : i < xs.len.val := hi
    simp! only [drag_force_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos live,
      bind_tc_ok, difference_spec, force]
    erw [call]
    rfl
  · intro i stop acc
    have done : ¬i < xs.len.val := not_lt.mpr stop
    simp! only [drag_force_loop.body, core.slice.iter.IteratorSliceIter.next, dif_neg done, bind_tc_ok]

theorem power_spec (seed : List Contribution) :
    drag_power cp neg triple xs field seed ⦃ y => y = seed ++ xs.val.flatMap (power field) ⦄ := by
  simp only [drag_power, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, drag_power_loop, ← flat]
  apply scan xs seed _ (drag_power_loop.body neg triple field)
  · intro i hi acc
    have call := read_speed h hi
    have live : i < xs.len.val := hi
    simp! only [drag_power_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos live,
      bind_tc_ok, neg, triple, record, power, List.append_assoc]
    erw [call]
    rfl
  · intro i stop acc
    have done : ¬i < xs.len.val := not_lt.mpr stop
    simp! only [drag_power_loop.body, core.slice.iter.IteratorSliceIter.next, dif_neg done, bind_tc_ok]

theorem row_spec (stride : Usize) (nonempty : 0 < xs.val.length)
    (positive : 0 < stride.val) (ghost : stride.val ≤ xs.val[0].«at».val) :
    drag_work_row cp neg triple xs field stride [] ⦃ r =>
      r.1.val = xs.val[0].«at».val / stride.val - 1 ∧ r.2 = xs.val.flatMap (power field) ⦄ := by
  obtain ⟨terms, call, eq⟩ := spec_imp_exists (power_spec h [])
  obtain ⟨f, get, rfl⟩ := spec_imp_exists (Slice.index_usize_spec xs 0#usize nonempty)
  change Slice.index_usize xs 0#usize = ok xs.val[0] at get
  obtain ⟨q, divide, hq⟩ := spec_imp_exists
    (Usize.div_spec xs.val[0].«at» (y := stride) positive.ne')
  have bound : 1 ≤ q.val := hq.symm ▸ Nat.div_pos ghost positive
  obtain ⟨j, sub, hj, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := q) (y := 1#usize) bound)
  simp only [drag_work_row, call, bind_tc_ok, get, divide, sub, spec_ok, eq, List.nil_append]
  exact ⟨hj.trans (congrArg (· - 1) hq), trivial⟩

end
end Navier.DragCapture
