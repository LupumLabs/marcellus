import Aeneas
import Mathlib.Tactic

/-! The pinned Rust slice search recurrence on the strictly ordered keys used by the collector. -/

open Aeneas Aeneas.Std Result

namespace NavierStokes3MixedLookupCapture

set_option autoImplicit false

abbrev SearchReply := core.result.Result Usize Usize

def orderAt {α : Type} [LinearOrder α] (value key : α) : Ordering :=
  if value < key then .lt else if key < value then .gt else .eq

theorem orderAt_lt {α : Type} [LinearOrder α] {a b : α} :
    orderAt a b = .lt ↔ a < b := by
  unfold orderAt
  by_cases ab : a < b
  · simp [ab]
  · by_cases ba : b < a <;> simp [ab, ba]

theorem orderAt_gt {α : Type} [LinearOrder α] {a b : α} :
    orderAt a b = .gt ↔ b < a := by
  unfold orderAt
  by_cases ab : a < b
  · simp [ab, ab.not_gt]
  · simp [ab]

theorem orderAt_eq {α : Type} [LinearOrder α] {a b : α} :
    orderAt a b = .eq ↔ a = b := by
  unfold orderAt
  rcases lt_trichotomy a b with ab | eq | ba
  · simp [ab, ab.ne]
  · simp [eq]
  · simp [ba, ba.not_gt, ba.ne']

def indexWord (i : Nat) : Result Usize :=
  if fits : i < 2 ^ UScalarTy.Usize.numBits then ok (Usize.ofNatCore i fits)
  else fail .maximumSizeExceeded

theorem indexWord_returns {i : Nat} (bound : i ≤ Usize.max) :
    ∃ w, indexWord i = ok w ∧ w.val = i := by
  have fits : i < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  exact ⟨Usize.ofNatCore i fits, by simp only [indexWord, dif_pos fits], Usize.ofNatCore_val_eq fits⟩

/-- All calls go through the same midpoint, base and size recurrence as Rust.
For the pure key closure, `probe` returns the ordering of a stored element with the target. -/
def searchBy {T : Type} (xs : Slice T) (probe : T → Result Ordering)
    (base size : Nat) : Result SearchReply :=
  if size = 0 then
    ok (.Err (0#usize))
  else if 1 < size then do
    let x ← Result.ofOption xs.val[base + size / 2]? .arrayOutOfBounds
    let cmp ← probe x
    searchBy xs probe (if cmp = .gt then base else base + size / 2) (size - size / 2)
  else do
    let x ← Result.ofOption xs.val[base]? .arrayOutOfBounds
    let cmp ← probe x
    let i ← indexWord (base + if cmp = .lt then 1 else 0)
    if cmp = .eq then ok (.Ok i) else ok (.Err i)
termination_by size
decreasing_by omega

/-- The pinned search does not lose a present key and indexes the right word.
The interval invariant also gives the precise Rust insertion index on a miss. -/
theorem searchBy_returns {α T : Type} [LinearOrder α] (xs : Slice T)
    (value : T → α) (key : α) (probe : T → Result Ordering)
    (exactProbe : ∀ x, probe x = ok (orderAt (value x) key))
    (sorted : xs.val.Pairwise (fun a b => value a < value b)) :
    ∃ result, searchBy xs probe 0 xs.val.length = ok result ∧
      (match result with
      | .Ok i => ∃ inside : i.val < xs.val.length, value xs.val[i.val] = key
      | .Err i =>
          i.val ≤ xs.val.length ∧
            (∀ k (inside : k < xs.val.length), k < i.val → value xs.val[k] < key) ∧
            (∀ k (inside : k < xs.val.length), i.val ≤ k → key < value xs.val[k])) := by
  have ordered {i k : Nat} (ik : i < k) (hi : i < xs.val.length) (hk : k < xs.val.length) :
      value xs.val[i] < value xs.val[k] := by
    exact List.pairwise_iff_getElem.mp sorted i k hi hk ik
  let post (result : SearchReply) : Prop :=
    match result with
    | .Ok i => ∃ inside : i.val < xs.val.length, value xs.val[i.val] = key
    | .Err i =>
        i.val ≤ xs.val.length ∧
          (∀ k (inside : k < xs.val.length), k < i.val → value xs.val[k] < key) ∧
          (∀ k (inside : k < xs.val.length), i.val ≤ k → key < value xs.val[k])
  have recurse (size : Nat) (positive : 0 < size) (base : Nat) (room : base + size ≤ xs.val.length)
      (before : ∀ k (inside : k < xs.val.length), k < base → value xs.val[k] < key)
      (after : ∀ k (inside : k < xs.val.length), base + size ≤ k → key < value xs.val[k]) :
      ∃ result, searchBy xs probe base size = ok result ∧ post result := by
    induction size using Nat.strong_induction_on generalizing base with
    | h size ih =>
      rw [searchBy]
      have size0 : size ≠ 0 := by omega
      rw [if_neg size0]
      by_cases next : 1 < size
      · rw [if_pos next]
        let mid := base + size / 2
        have mid_in : mid < xs.val.length := by dsimp [mid]; omega
        have mid_gt (g : key < value xs.val[mid]) :
            ∀ k (inside : k < xs.val.length), base + (size - size / 2) ≤ k → key < value xs.val[k] := by
          intro k inside hk
          have m : mid ≤ k := by dsimp [mid]; omega
          rcases m.lt_or_eq with lt | eq
          · exact g.trans (ordered lt mid_in inside)
          · subst k
            exact g
        have mid_le (g : value xs.val[mid] ≤ key) :
            ∀ k (inside : k < xs.val.length), k < mid → value xs.val[k] < key :=
          fun _ inside hk => (ordered hk inside mid_in).trans_le g
        have read : Result.ofOption xs.val[base + size / 2]? .arrayOutOfBounds = ok xs.val[mid] := by
          rw [show base + size / 2 = mid from rfl, List.getElem?_eq_getElem mid_in]
          rfl
        simp only [read, bind_tc_ok, exactProbe]
        by_cases gt : key < value xs.val[mid]
        · rw [if_pos (orderAt_gt.mpr gt)]
          exact ih (size - size / 2) (by omega) (by omega) base (by omega) before (mid_gt gt)
        · rw [if_neg (mt orderAt_gt.mp gt)]
          exact ih (size - size / 2) (by omega) (by omega) mid (by dsimp [mid]; omega)
            (mid_le (le_of_not_gt gt)) (by
              intro k inside h
              apply after k inside
              dsimp [mid] at h
              omega)
      · rw [if_neg next]
        have one : size = 1 := by omega
        have inside : base < xs.val.length := by omega
        have read : Result.ofOption xs.val[base]? .arrayOutOfBounds = ok xs.val[base] := by
          rw [List.getElem?_eq_getElem inside]
          rfl
        simp only [read, bind_tc_ok, exactProbe]
        obtain ⟨here, hereCall, hereVal⟩ := indexWord_returns (show base ≤ Usize.max from
          inside.le.trans xs.length_ineq)
        obtain ⟨nextWord, nextCall, nextVal⟩ := indexWord_returns (show base + 1 ≤ Usize.max from
          (by omega : base + 1 ≤ xs.val.length).trans xs.length_ineq)
        rcases lt_trichotomy (value xs.val[base]) key with lt | eq | gt
        · have less := orderAt_lt.mpr lt
          simp only [less, if_true, nextCall, bind_tc_ok, reduceCtorEq, if_false]
          refine ⟨.Err nextWord, rfl, ?_⟩
          change nextWord.val ≤ xs.val.length ∧ _ ∧ _
          rw [nextVal]
          refine ⟨by omega, ?_, fun k hk bound => after k hk (by omega)⟩
          intro k hk bound
          by_cases earlier : k < base
          · exact before k hk earlier
          · have e : k = base := by omega
            subst k
            exact lt
        · have same := orderAt_eq.mpr eq
          simp only [same, reduceCtorEq, if_false, Nat.add_zero, hereCall, bind_tc_ok, if_true]
          refine ⟨.Ok here, rfl, ?_⟩
          change ∃ h : here.val < xs.val.length, value xs.val[here.val] = key
          exact ⟨hereVal ▸ inside, by simp only [hereVal, eq]⟩
        · have more := orderAt_gt.mpr gt
          simp only [more, reduceCtorEq, if_false, Nat.add_zero, hereCall, bind_tc_ok]
          refine ⟨.Err here, rfl, ?_⟩
          change here.val ≤ xs.val.length ∧ _ ∧ _
          rw [hereVal]
          refine ⟨inside.le, before, ?_⟩
          intro k hk bound
          by_cases later : base < k
          · exact after k hk (by omega)
          · have e : k = base := by omega
            subst k
            exact gt
  by_cases positive : 0 < xs.val.length
  · exact recurse xs.val.length positive 0 (by omega) (by simp) (by omega)
  · have empty : xs.val.length = 0 := by omega
    refine ⟨.Err (0#usize), ?_, ?_⟩
    · rw [empty, searchBy, if_pos rfl]
    · exact ⟨Nat.zero_le _, fun k h _ => (by omega : False).elim, fun k h _ => (by omega : False).elim⟩

end NavierStokes3MixedLookupCapture

/-- info: 'NavierStokes3MixedLookupCapture.searchBy_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedLookupCapture.searchBy_returns
