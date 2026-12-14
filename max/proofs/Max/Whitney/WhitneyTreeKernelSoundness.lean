import Max.Generated.WhitneyTreeSource
import Max.Whitney.WhitneyChainKernelSoundness
import Max.Whitney.WhitneyPatchTreeTopology

/-! Correctness of the bounded verifier's parent-order scan and one-pass top count. -/

namespace Max.WhitneyTreeKernelSoundness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxWhitneyTreeSource.patch_curl.tree.kernel
open WhitneyChainKernelSoundness (bitAt)
open WhitneyPatchTreeTopology (Rooted Subtree RunningIntersection Admitted top)

set_option autoImplicit false

/-- Entry `j` of the parent word names the parent of patch `j + 1`. -/
def parentAt (parents : Slice Usize) (j : Nat) : Nat := (parents.val[j]?.getD 0#usize).val

/-- Every recorded parent precedes its child. -/
def RootedWord (parents : Slice Usize) : Prop := ∀ j < parents.length, parentAt parents j ≤ j

/-- `patch` is the first patch whose recorded parent does not precede it. -/
def FirstLate (parents : Slice Usize) (patch : Nat) : Prop :=
  ∃ j, patch = j + 1 ∧ j < parents.length ∧ j < parentAt parents j ∧
    ∀ i < j, parentAt parents i ≤ i

private theorem read_word {α : Type} (xs : Slice α) (i : Usize) (fallback : α)
    (h : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem advance_index (i : Usize) {limit : Nat} (within : i.val < limit)
    (fits : limit ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem late_run (parents : Slice Usize)
    (body : Usize → Result (ControlFlow Usize (Option Usize)))
    (stop : ∀ i : Usize, i.val = parents.length → body i = ok (done none))
    (found : ∀ i : Usize, i.val < parents.length → i.val < parentAt parents i.val →
      ∃ k : Usize, k.val = i.val + 1 ∧ body i = ok (done (some k)))
    (advance : ∀ i : Usize, i.val < parents.length → parentAt parents i.val ≤ i.val →
      ∃ next : Usize, next.val = i.val + 1 ∧ body i = ok (cont next))
    (i : Usize) (bounded : i.val ≤ parents.length)
    (before : ∀ j < i.val, parentAt parents j ≤ j) :
    ∃ r, loop body i = ok r ∧ (r = none → RootedWord parents) ∧
      ∀ k : Usize, r = some k → FirstLate parents k.val := by
  rw [loop.eq_1]
  by_cases inside : i.val < parents.length
  · by_cases late : i.val < parentAt parents i.val
    · obtain ⟨k, kVal, step⟩ := found i inside late
      refine ⟨some k, by simp [step], by simp, ?_⟩
      intro k' same
      obtain rfl := Option.some.inj same.symm
      exact ⟨i.val, kVal, inside, late, before⟩
    · obtain ⟨next, nextVal, step⟩ := advance i inside (by omega)
      obtain ⟨r, ran, rooted, first⟩ := late_run parents body stop found advance next (by omega)
        (fun j hj => by
          by_cases here : j = i.val
          · subst here
            omega
          · exact before j (by omega))
      exact ⟨r, by simpa [step] using ran, rooted, first⟩
  · have endAt : i.val = parents.length := by omega
    refine ⟨none, by simp [stop i endAt], fun _ j hj => before j (endAt ▸ hj), by simp⟩
termination_by parents.length - i.val
decreasing_by omega

/-- The captured parent scan always returns. It returns `none` exactly on a rooted parent word,
and otherwise the first patch whose parent does not precede it. -/
theorem first_late_parent_spec (parents : Slice Usize) :
    ∃ r, first_late_parent parents = ok r ∧ (r = none ↔ RootedWord parents) ∧
      ∀ k : Usize, r = some k → FirstLate parents k.val := by
  have read (i : Usize) (inside : i.val < parents.length) :
      ∃ x : Usize, x.val = parentAt parents i.val ∧ parents.index_usize i = ok x :=
    ⟨_, rfl, read_word parents i 0#usize inside⟩
  obtain ⟨r, ran, rooted, first⟩ := late_run parents (first_late_parent_loop.body parents)
    (fun i endAt => by simp [first_late_parent_loop.body, endAt])
    (fun i inside late => by
      obtain ⟨k, step, kVal⟩ := advance_index i inside parents.length_ineq
      obtain ⟨x, xVal, read⟩ := read i inside
      have late' : i.val < x.val := xVal ▸ late
      exact ⟨k, kVal, by simp [first_late_parent_loop.body, inside, read, late', step]⟩)
    (fun i inside early => by
      obtain ⟨k, step, kVal⟩ := advance_index i inside parents.length_ineq
      obtain ⟨x, xVal, read⟩ := read i inside
      have early' : ¬ i.val < x.val := by omega
      exact ⟨k, kVal, by simp [first_late_parent_loop.body, inside, read, early', step]⟩)
    0#usize (by simp) (by simp)
  refine ⟨r, ran, ⟨rooted, fun word => ?_⟩, first⟩
  cases r with
  | none => rfl
  | some k =>
    obtain ⟨j, -, inside, late, -⟩ := first k rfl
    exact absurd (word j inside) (by omega)

theorem first_late_parent_eq_none_iff (parents : Slice Usize) :
    first_late_parent parents = ok none ↔ RootedWord parents := by
  obtain ⟨r, ran, rooted, -⟩ := first_late_parent_spec parents
  rw [ran, ← rooted, Result.ok.injEq]

/-- A word recording `parent` is rooted exactly when `parent` is. -/
theorem rootedWord_iff {n : ℕ} (parent : Fin n → Fin (n + 1)) (parents : Slice Usize)
    (shape : parents.length = n) (record : ∀ j : Fin n, parentAt parents j = parent j) :
    RootedWord parents ↔ Rooted parent := by
  constructor
  · intro word j
    rw [Fin.lt_def, Fin.val_succ, ← record j]
    exact Nat.lt_succ_of_le (word j (shape ▸ j.isLt))
  · intro rooted j hj
    have lt := rooted ⟨j, shape ▸ hj⟩
    rw [Fin.lt_def, Fin.val_succ, ← record] at lt
    exact Nat.le_of_lt_succ lt

/-- The captured parent scan accepts exactly the rooted parent arrays. -/
theorem first_late_parent_iff_rooted {n : ℕ} (parent : Fin n → Fin (n + 1))
    (parents : Slice Usize) (shape : parents.length = n)
    (record : ∀ j : Fin n, parentAt parents j = parent j) :
    first_late_parent parents = ok none ↔ Rooted parent :=
  (first_late_parent_eq_none_iff parents).trans (rootedWord_iff parent parents shape record)

/-- The scan's test at patch `i`: present, and the root or without its parent. -/
def topAt (parents : Slice Usize) (occurs : Slice Bool) (i : Nat) : Bool :=
  bitAt occurs i && (i == 0 || !bitAt occurs (parentAt parents (i - 1)))

/-- Number of tops among the first `k` patches. -/
def topCount (parents : Slice Usize) (occurs : Slice Bool) (k : Nat) : Nat :=
  ∑ i ∈ Finset.range k, if topAt parents occurs i then 1 else 0

private theorem topCount_succ (parents : Slice Usize) (occurs : Slice Bool) (k : Nat) :
    topCount parents occurs (k + 1) =
      topCount parents occurs k + if topAt parents occurs k then 1 else 0 :=
  Finset.sum_range_succ _ k

private theorem topCount_le (parents : Slice Usize) (occurs : Slice Bool) (k : Nat) :
    topCount parents occurs k ≤ k := by
  induction k with
  | zero => simp [topCount]
  | succ k ih =>
    rw [topCount_succ]
    split <;> omega

private abbrev CountState := I32 × Usize

private theorem count_run (body : CountState → Result (ControlFlow CountState I32))
    (limit : Nat) (count : Nat → Int)
    (step : ∀ (t : I32) (i : Usize), t.val = count i.val → i.val < limit →
      ∃ t' j, body (t, i) = ok (cont (t', j)) ∧ j.val = i.val + 1 ∧ t'.val = count (i.val + 1))
    (stop : ∀ (t : I32) (i : Usize), i.val = limit → body (t, i) = ok (done t))
    (t : I32) (i : Usize) (bounded : i.val ≤ limit) (counted : t.val = count i.val) :
    ∃ out : I32, loop body (t, i) = ok out ∧ out.val = count limit := by
  rw [loop.eq_1]
  by_cases inside : i.val < limit
  · obtain ⟨t', j, ran, inc, next⟩ := step t i counted inside
    obtain ⟨out, rest, value⟩ :=
      count_run body limit count step stop t' j (by omega) (by rw [inc]; exact next)
    exact ⟨out, by simpa [ran] using rest, value⟩
  · have endAt : i.val = limit := by omega
    exact ⟨t, by simp [stop t i endAt], endAt ▸ counted⟩
termination_by limit - i.val
decreasing_by omega

private theorem add_one (t : I32) {k : Nat} (counted : t.val = k) (fits : k + 1 < 2 ^ 31) :
    ∃ t', t + 1#i32 = ok t' ∧ t'.val = k + 1 := by
  have small : (k : Int) + 1 ≤ 2147483647 := by omega
  obtain ⟨t', run, value⟩ := spec_imp_exists (I32.add_spec (x := t) (y := 1#i32)
    (by rw [counted, I32.min_eq]; simp; omega) (by rw [counted, I32.max_eq]; simpa using small))
  exact ⟨t', run, by simp [value, counted]⟩

/-- On one occurrence per patch and a rooted parent word, the captured scan counts the tops
and accepts when there is at most one. The `i32` count cannot overflow below `2^31` patches.
The caller bounds the patch count at 64. -/
theorem tops_at_most_one_spec (parents : Slice Usize) (occurs : Slice Bool)
    (shape : occurs.length = parents.length + 1) (rooted : RootedWord parents)
    (fits : occurs.length < 2 ^ 31) :
    tops_at_most_one parents occurs =
      ok (decide (topCount parents occurs occurs.length ≤ 1)) := by
  let body := fun (s : CountState) => tops_at_most_one_loop.body parents occurs s.1 s.2
  let count := fun k => (topCount parents occurs k : Int)
  have step (t : I32) (i : Usize) (counted : t.val = count i.val) (inside : i.val < occurs.length) :
      ∃ t' j, body (t, i) = ok (cont (t', j)) ∧ j.val = i.val + 1 ∧
        t'.val = count (i.val + 1) := by
    have below := topCount_le parents occurs i.val
    have counted' : t.val = (topCount parents occurs i.val : Int) := counted
    have next : count (i.val + 1) =
        count i.val + if topAt parents occurs i.val then 1 else 0 := by
      simp only [count, topCount_succ]
      split <;> simp
    obtain ⟨j, inc, jVal⟩ := advance_index i inside occurs.length_ineq
    obtain ⟨b, hb, read⟩ : ∃ b, bitAt occurs i.val = b ∧ occurs.index_usize i = ok b :=
      ⟨_, rfl, read_word occurs i false inside⟩
    cases b with
    | false =>
      refine ⟨t, j, ?_, jVal, ?_⟩
      · simp [body, tops_at_most_one_loop.body, inside, read, inc]
      · rw [next, counted]
        simp [topAt, hb]
    | true =>
      by_cases root : i = 0#usize
      · have rootVal : i.val = 0 := by simp [root]
        obtain ⟨t', run, value⟩ := add_one t counted' (by omega)
        refine ⟨t', j, ?_, jVal, ?_⟩
        · simp [body, tops_at_most_one_loop.body, inside, read, if_pos root, run, inc]
        · have hb0 : bitAt occurs 0 = true := rootVal ▸ hb
          rw [next, value]
          simp [count, topAt, hb0, rootVal]
      · have rootVal : i.val ≠ 0 := fun h => root ((UScalar.eq_equiv i 0#usize).mpr (by simpa using h))
        obtain ⟨i1, sub, i1Val⟩ := spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize)
          (by simp; omega))
        have i1Lt : i1.val < parents.length := by simp at i1Val; omega
        have i1Eq : i1.val = i.val - 1 := by simp at i1Val; omega
        obtain ⟨i2, i2Val, readParent⟩ : ∃ i2 : Usize, i2.val = parentAt parents (i.val - 1) ∧
            parents.index_usize i1 = ok i2 :=
          ⟨_, by simp [parentAt, i1Eq], read_word parents i1 0#usize i1Lt⟩
        have i2Lt : i2.val < occurs.length := by
          have := rooted (i.val - 1) (by omega)
          omega
        obtain ⟨b1, hb1, readBit⟩ : ∃ b1, bitAt occurs (parentAt parents (i.val - 1)) = b1 ∧
            occurs.index_usize i2 = ok b1 :=
          ⟨_, by rw [← i2Val]; rfl, read_word occurs i2 false i2Lt⟩
        cases b1 with
        | true =>
          refine ⟨t, j, ?_, jVal, ?_⟩
          · simp [body, tops_at_most_one_loop.body, inside, read, if_neg root, sub, readParent,
              readBit, inc]
          · rw [next, counted]
            simp [topAt, hb, rootVal, hb1]
        | false =>
          obtain ⟨t', run, value⟩ := add_one t counted' (by omega)
          refine ⟨t', j, ?_, jVal, ?_⟩
          · simp [body, tops_at_most_one_loop.body, inside, read, sub, readParent, readBit, run, inc]
          · rw [next, value]
            simp [count, topAt, hb, hb1]
  have stop (t : I32) (i : Usize) (endAt : i.val = occurs.length) :
      body (t, i) = ok (done t) := by
    simp [body, tops_at_most_one_loop.body, endAt]
  obtain ⟨out, ran, value⟩ := count_run body occurs.length count step stop 0#i32 0#usize
    (by simp) (by simp [count, topCount])
  have total : tops_at_most_one_loop parents occurs 0#i32 0#usize = ok out := ran
  simp only [tops_at_most_one, total, bind_tc_ok, Result.ok.injEq, decide_eq_decide]
  rw [IScalar.le_equiv, value]
  simp [count]

/-- With a word recording `parent`, the counted tops are those of the topology's checker. -/
theorem topCount_eq_card {n : ℕ} (parent : Fin n → Fin (n + 1)) (parents : Slice Usize)
    (occurs : Slice Bool) (record : ∀ j : Fin n, parentAt parents j = parent j) :
    topCount parents occurs (n + 1) =
      (Finset.univ.filter fun i => top parent (fun i => bitAt occurs i.val) i = true).card := by
  rw [Finset.card_filter, topCount, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  cases i using Fin.cases with
  | zero => simp [top, topAt]
  | succ j => simp [top, topAt, record j]

/-- On a rooted tree, acceptance of a word is connectivity of the patches it marks. -/
theorem tops_at_most_one_iff_subtree {n : ℕ} (parent : Fin n → Fin (n + 1))
    (parents : Slice Usize) (occurs : Slice Bool) (shape : parents.length = n)
    (width : occurs.length = n + 1) (record : ∀ j : Fin n, parentAt parents j = parent j)
    (rooted : Rooted parent) (fits : n + 1 < 2 ^ 31) :
    tops_at_most_one parents occurs = ok true ↔ Subtree parent {i | bitAt occurs i.val = true} := by
  rw [tops_at_most_one_spec parents occurs (by omega)
      ((rootedWord_iff parent parents shape record).mpr rooted) (by omega),
    WhitneyPatchTreeTopology.subtree_iff_tops rooted, width,
    topCount_eq_card parent parents occurs record, Result.ok.injEq, decide_eq_true_iff]

/-- When each scanned word gives actual membership, acceptance for every edge is running
intersection on the rooted tree. -/
theorem supports_iff_runningIntersection {n : ℕ} {E : Type*} (active : Fin (n + 1) → Set E)
    (parent : Fin n → Fin (n + 1)) (parents : Slice Usize) (shape : parents.length = n)
    (record : ∀ j : Fin n, parentAt parents j = parent j) (rooted : Rooted parent)
    (fits : n + 1 < 2 ^ 31) (words : E → Slice Bool) (width : ∀ e, (words e).length = n + 1)
    (membership : ∀ e (i : Fin (n + 1)), bitAt (words e) i.val = true ↔ e ∈ active i) :
    (∀ e, tops_at_most_one parents (words e) = ok true) ↔ RunningIntersection active parent := by
  refine forall_congr' fun e => ?_
  rw [tops_at_most_one_iff_subtree parent parents (words e) shape (width e) record rooted fits]
  exact iff_of_eq (congrArg _ (Set.ext fun i => membership e i))

/-- The parent scan and every support scan accept exactly the admitted tree topology. -/
theorem scans_iff_admitted {n : ℕ} {E : Type*} (active : Fin (n + 1) → Set E)
    (parent : Fin n → Fin (n + 1)) (parents : Slice Usize) (shape : parents.length = n)
    (record : ∀ j : Fin n, parentAt parents j = parent j) (fits : n + 1 < 2 ^ 31)
    (words : E → Slice Bool) (width : ∀ e, (words e).length = n + 1)
    (membership : ∀ e (i : Fin (n + 1)), bitAt (words e) i.val = true ↔ e ∈ active i) :
    (first_late_parent parents = ok none ∧ ∀ e, tops_at_most_one parents (words e) = ok true) ↔
      Admitted active parent := by
  rw [first_late_parent_iff_rooted parent parents shape record]
  constructor
  · rintro ⟨rooted, accepted⟩
    exact ⟨rooted, (supports_iff_runningIntersection active parent parents shape record rooted
      fits words width membership).mp accepted⟩
  · rintro ⟨rooted, running⟩
    exact ⟨rooted, (supports_iff_runningIntersection active parent parents shape record rooted
      fits words width membership).mpr running⟩

end Max.WhitneyTreeKernelSoundness

/-- info: 'Max.WhitneyTreeKernelSoundness.first_late_parent_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelSoundness.first_late_parent_spec

/-- info: 'Max.WhitneyTreeKernelSoundness.first_late_parent_iff_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelSoundness.first_late_parent_iff_rooted

/-- info: 'Max.WhitneyTreeKernelSoundness.tops_at_most_one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelSoundness.tops_at_most_one_spec

/-- info: 'Max.WhitneyTreeKernelSoundness.tops_at_most_one_iff_subtree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelSoundness.tops_at_most_one_iff_subtree

/-- info: 'Max.WhitneyTreeKernelSoundness.supports_iff_runningIntersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelSoundness.supports_iff_runningIntersection

/-- info: 'Max.WhitneyTreeKernelSoundness.scans_iff_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelSoundness.scans_iff_admitted
