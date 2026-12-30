import Aeneas

/-! In-place row loops for stage updates, pressure and transport. -/

namespace Navier.RowUpdate

open Aeneas Aeneas.Std Result WP ControlFlow

set_option autoImplicit false

variable {T : Type} [Inhabited T]

theorem read (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  rwa [getElem!_pos v.val i.val h]

/-- Invariant after consuming a prefix of a row. The tail, including the
next value to update, is still the original input. -/
def Prefix (lane : ℕ → T → T) (current : Slice T) (n : ℕ) (row : Slice T) : Prop :=
  row.val.length = current.val.length ∧
    ∀ i < current.val.length, row.val[i]! =
      if i < n then lane i current.val[i]!
      else current.val[i]!

private theorem extend (lane : ℕ → T → T) (current : Slice T)
    (i : Usize) (row : Slice T) (h : Prefix lane current i.val row)
    (inside : i.val < current.val.length) :
    Prefix lane current (i.val + 1)
      (row.set i (lane i.val row.val[i.val]!)) := by
  have len := h.1
  refine ⟨by simp [Slice.set_val_eq, len], ?_⟩
  intro j hj
  rw [Slice.set_val_eq]
  have ok : j < row.val.length := by omega
  by_cases same : j = i.val
  · subst j
    rw [h.2 _ inside, if_neg (lt_irrefl _)]
    simp [getElem!_pos, inside, len]
  · have test : j < i.val + 1 ↔ j < i.val := by omega
    simp only [test]
    rw [← h.2 j hj, getElem!_pos _ j (by simpa using ok), getElem!_pos row.val j ok]
    exact List.getElem_set_ne (Ne.symm same) _

abbrev Iter := core.ops.range.Range Usize
abbrev LoopBody (T : Type) := Iter → Slice T →
  Result (ControlFlow (Iter × Slice T) (Slice T))

theorem window (body : LoopBody T) (lane : ℕ → T → T) (current : Slice T) (span : Iter)
    (ordered : span.start.val ≤ span.end.val) (fits : span.end.val ≤ current.val.length)
    (step : ∀ (it next : Iter) (row : Slice T),
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, next) →
      it.start.val < current.val.length → it.start.val < row.val.length →
      body it row = ok (cont (next, row.set it.start (lane it.start.val row.val[it.start.val]!))))
    (stop : ∀ (it next : Iter) (row : Slice T),
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, next) →
      body it row = ok (done row)) :
    loop (fun (it, row) => body it row) (span, current) ⦃ final =>
      final.val.length = current.val.length ∧ ∀ i < current.val.length,
        final.val[i]! = if span.start.val ≤ i ∧ i < span.end.val then lane i current.val[i]!
          else current.val[i]! ⦄ := by
  let update := fun (j : ℕ) (v : T) => if span.start.val ≤ j then lane j v else v
  apply loop.spec_decr_nat
    (measure := fun state : Iter × Slice T => span.end.val - state.1.start.val)
    (inv := fun state => state.1.end.val = span.end.val ∧
      span.start.val ≤ state.1.start.val ∧ state.1.start.val ≤ span.end.val ∧
        Prefix update current state.1.start.val state.2)
  · rintro ⟨it, row⟩ ⟨last, lower, pos, updated⟩
    dsimp only at last lower pos updated ⊢
    by_cases live : it.start.val < it.end.val
    · obtain ⟨⟨_, next⟩, call, rfl, start, finish⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it live)
      have inside : it.start.val < current.val.length := by omega
      have room : it.start.val < row.val.length := by rw [updated.1]; exact inside
      rw [step it next row call inside room, spec_ok]
      dsimp only
      refine ⟨⟨by rw [finish, last], by omega, by omega, ?_⟩, by omega⟩
      have more := extend update current it.start row updated inside
      rw [show update it.start.val row.val[it.start.val]! =
        lane it.start.val row.val[it.start.val]! from if_pos lower] at more
      rwa [start]
    · obtain ⟨⟨_, next⟩, call, rfl, _⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rw [stop it next row call, spec_ok]
      refine ⟨updated.1, fun i hi => ?_⟩
      rw [updated.2 i hi, show it.start.val = span.end.val by omega]
      by_cases h : i < span.end.val <;> simp [h, update]
  · refine ⟨rfl, le_rfl, ordered, rfl, fun i _ => ?_⟩
    by_cases h : i < span.start.val
    · simp [h, update, Nat.not_le.mpr h]
    · rw [if_neg h]

theorem indexed (body : LoopBody T) (lane : ℕ → T → T) (current : Slice T)
    (step : ∀ (it next : Iter) (row : Slice T),
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, next) →
      it.start.val < current.val.length → it.start.val < row.val.length →
      body it row = ok (cont (next, row.set it.start (lane it.start.val row.val[it.start.val]!))))
    (stop : ∀ (it next : Iter) (row : Slice T),
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, next) →
      body it row = ok (done row)) :
    loop (fun (it, row) => body it row) (⟨0#usize, current.len⟩, current) ⦃ final =>
      final.val.length = current.val.length ∧ ∀ i < current.val.length,
        final.val[i]! = lane i current.val[i]! ⦄ := by
  obtain ⟨y, call, len, data⟩ := spec_imp_exists
    (window body lane current ⟨0#usize, current.len⟩ (Nat.zero_le _) le_rfl step stop)
  rw [call, spec_ok]
  refine ⟨len, fun i hi => ?_⟩
  exact (data i hi).trans (if_pos ⟨Nat.zero_le _, hi⟩)

abbrev Body (T : Type) := Slice T → Slice T → Iter → Slice T →
  Result (ControlFlow (Iter × Slice T) (Slice T))

/-- Restrict both inputs to the writable length before iterating. -/
def run (body : Body T) (current left right : Slice T) : Result (Slice T) := do
  let a ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨current.len⟩ left
  let b ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨current.len⟩ right
  loop (fun (it, row) => body a b it row) (⟨0#usize, current.len⟩, current)

variable (body : Body T) (lane : T → T → T → T)
  (step : ∀ (a b : Slice T) (it next : Iter) (row : Slice T),
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, next) →
    it.start.val < a.val.length → it.start.val < row.val.length → it.start.val < b.val.length →
    body a b it row = ok (cont (next, row.set it.start
      (lane a.val[it.start.val]! row.val[it.start.val]! b.val[it.start.val]!))))
  (stop : ∀ (a b : Slice T) (it next : Iter) (row : Slice T),
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, next) →
    body a b it row = ok (done row))

include step stop

theorem map (current left right : Slice T)
    (hl : current.val.length ≤ left.val.length)
    (hr : current.val.length ≤ right.val.length) :
    run body current left right ⦃ final =>
      final.val.length = current.val.length ∧ ∀ i < current.val.length,
        final.val[i]! = lane left.val[i]! current.val[i]! right.val[i]! ⦄ := by
  obtain ⟨a, ra, av, al⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨current.len⟩ left hl)
  obtain ⟨b, rb, bv, bl⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨current.len⟩ right hr)
  change a.val.length = current.val.length at al
  change b.val.length = current.val.length at bl
  obtain ⟨out, call, len, data⟩ := spec_imp_exists
    (indexed (body a b) (fun i x => lane a.val[i]! x b.val[i]!) current
      (fun it next row call hi room => step a b it next row call
        (by rwa [al]) room (by rwa [bl])) (stop a b))
  simp only [run, ra, rb, bind_tc_ok, call, spec_ok]
  change a.val = left.val.slice 0 current.val.length at av
  change b.val = right.val.slice 0 current.val.length at bv
  refine ⟨len, fun i hi => ?_⟩
  rw [data i hi, av, bv, List.getElem!_slice 0 _ i _ ⟨hl, by simpa using hi⟩,
    List.getElem!_slice 0 _ i _ ⟨hr, by simpa using hi⟩, zero_add]

/-- info: 'Navier.RowUpdate.window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window

/-- info: 'Navier.RowUpdate.indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms indexed

/-- info: 'Navier.RowUpdate.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map

end Navier.RowUpdate
