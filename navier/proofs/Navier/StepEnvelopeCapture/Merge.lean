import Navier.StepEnvelopeCapture.Axes

/-! The interface to the min-heap in `highest_drag_rate`. Each source
has strictly increasing face keys. The heap emits the least remaining
key and advances exactly that stream. -/

namespace Navier.StepEnvelopeCapture.Drag

set_option autoImplicit false
noncomputable section

variable {α ι : Type} [LinearOrder α] [DecidableEq ι]

structure Entry (α : Type) where
  face : α
  rate : Magnitude

def charge (f : α) (x : Entry α) : ℝ := if x.face = f then x.rate.value else 0

def load (f : α) (l : List (Entry α)) : ℝ := (l.map (charge f)).sum

theorem load_nonneg (f : α) (l : List (Entry α)) : 0 ≤ load f l := by
  induction l with
  | nil => simp [load]
  | cons x xs ih =>
    change 0 ≤ charge f x + load f xs
    exact add_nonneg (by unfold charge; split; exact x.rate.nonneg; exact le_rfl) ih

/-- Put the emitted entry back on its stream. It precedes both the
next entry on that stream and the heads of every other stream. -/
inductive Merge : (ι → List (Entry α)) → List (Entry α) → Prop
  | empty : Merge (fun _ => []) []
  | pop {s : ι → List (Entry α)} {out : List (Entry α)} (i : ι) (x : Entry α)
      (least : ∀ j y, (s j).head? = some y → x.face ≤ y.face)
      (tail : Merge s out) :
      Merge (fun j => if j = i then x :: s j else s j) (x :: out)

theorem Merge.head {s : ι → List (Entry α)} {x : Entry α} {xs : List (Entry α)}
    (trace : Merge s (x :: xs)) : ∃ i, (s i).head? = some x := by
  cases trace with
  | pop i _ _ _ => exact ⟨i, by simp⟩

theorem Merge.ordered {s : ι → List (Entry α)} {out : List (Entry α)}
    (trace : Merge s out) : out.Pairwise (fun x y => x.face ≤ y.face) := by
  induction trace with
  | empty => simp
  | @pop s out i x least tail ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    cases out with
    | nil => simp
    | cons y ys =>
      obtain ⟨j, hy⟩ := tail.head
      have xy := least j y hy
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact xy
      · exact xy.trans ((List.pairwise_cons.mp ih).1 z hz)

/-- Every rate contributes once, including repeated keys across streams. -/
theorem Merge.total [Fintype ι] {s : ι → List (Entry α)} {out : List (Entry α)}
    (trace : Merge s out) (f : α) : load f out = ∑ i, load f (s i) := by
  induction trace with
  | empty => simp [load]
  | @pop s out i x _ _ ih =>
    have step (j : ι) : load f (if j = i then x :: s j else s j) =
        (if j = i then charge f x else 0) + load f (s j) := by
      split <;> simp [load]
    simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← ih]
    simp [load]


theorem load_append (f : α) (l : List (Entry α)) (x : Entry α) :
    load f (l ++ [x]) = load f l + charge f x := by simp [load]

theorem unused {f : α} {l : List (Entry α)} (fresh : ∀ y ∈ l, y.face ≠ f) :
    load f l = 0 := by
  induction l with
  | nil => simp [load]
  | cons y ys ih =>
    change charge f y + load f ys = 0
    rw [ih (fun z hz => fresh z (List.mem_cons_of_mem y hz)), charge,
      if_neg (fresh y List.mem_cons_self), add_zero]

/-- On a change of key there is no earlier contribution to retain. -/
theorem reset {l : List (Entry α)} {x : Entry α}
    (ordered : (l ++ [x]).Pairwise (fun a b => a.face ≤ b.face))
    (newFace : l.getLast?.map Entry.face ≠ some x.face) : load x.face l = 0 := by
  apply unused
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y _ =>
    obtain ⟨left, _, right⟩ := List.pairwise_append.mp ordered
    have le := right y (by simp) x (by simp)
    have ne : y.face ≠ x.face := by simpa using newFace
    have lt := le.lt_of_ne ne
    intro z hz
    rcases List.mem_append.mp hz with early | last
    · exact (lt_of_le_of_lt ((List.pairwise_append.mp left).2.2 z early y (by simp)) lt).ne
    · obtain rfl := List.mem_singleton.mp last
      exact ne

/-- Single-drag fast path. Construction rejects duplicate faces. -/
theorem single (l : List (Entry α)) (unique : (l.map Entry.face).Nodup) (f : α) :
    load f l ≤ l.foldl (fun peak x => max peak x.rate.value) 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [load]
  | append_singleton ys y ih =>
    rw [List.map_append, List.map_singleton, List.nodup_append] at unique
    rw [load_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases atFace : y.face = f
    · have zero : load f ys = 0 := by
        apply unused
        intro z hz eq
        exact unique.2.2 z.face (List.mem_map.mpr ⟨z, hz, rfl⟩) y.face (by simp)
          (eq.trans atFace.symm)
      rw [zero, charge, if_pos atFace, zero_add]
      exact le_max_right _ _
    · rw [charge, if_neg atFace, add_zero]
      exact (ih unique.1).trans (le_max_left _ _)

end

/-- info: 'Navier.StepEnvelopeCapture.Drag.Merge.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Merge.ordered

/-- info: 'Navier.StepEnvelopeCapture.Drag.Merge.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Merge.total

/-- info: 'Navier.StepEnvelopeCapture.Drag.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single

end Navier.StepEnvelopeCapture.Drag
