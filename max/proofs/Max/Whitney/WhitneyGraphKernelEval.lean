import Max.Generated.WhitneyGraphSource

/-! Kernel-reducible execution of the captured Whitney seam-graph scans. The fuel covers every
index increment plus the final bounds test, including empty inputs. The inner seam search of
`earlier_neighbors` is replaced by its own fueled run before the outer scan is unrolled. -/

namespace Max.WhitneyGraphKernelEval

open Aeneas Aeneas.Std Result ControlFlow
open MaxWhitneyGraphSource.patch_curl.graph.kernel

set_option autoImplicit false

private def runSteps {S R : Type} (body : S → Result (ControlFlow S R)) :
    Nat → S → Result R
  | 0, _ => .div
  | fuel + 1, s => do
    let flow ← body s
    match flow with
    | .done out => ok out
    | .cont next => runSteps body fuel next

private def OnContinue {S R : Type} (p : S → Prop) : Result (ControlFlow S R) → Prop
  | .ok (.cont next) => p next
  | _ => True

private theorem onContinue_bind {A S R : Type} {p : S → Prop} {x : Result A}
    {f : A → Result (ControlFlow S R)} (h : ∀ a, OnContinue p (f a)) :
    OnContinue p (x >>= f) := by
  cases x with
  | fail | div => trivial
  | ok a => exact h a

private theorem steps_eq {S R : Type} (body : S → Result (ControlFlow S R))
    (remaining : S → Nat) (progress : ∀ s, OnContinue (fun t => remaining t < remaining s) (body s))
    (fuel : Nat) (s : S) (bound : remaining s < fuel) :
    runSteps body fuel s = loop body s := by
  induction fuel generalizing s with
  | zero => omega
  | succ n ih =>
    rw [loop.eq_1]
    cases step : body s with
    | fail | div => simp [runSteps, step]
    | ok f =>
      cases f with
      | done out => simp [runSteps, step]
      | cont t =>
        have pr := progress s
        rw [step] at pr
        change remaining t < remaining s at pr
        simp only [runSteps, step, bind_tc_ok]
        exact ih t (by omega)

private theorem advance (i : Usize) {len : Nat} (inside : i.val < len)
    (fits : len ≤ Usize.max) : ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  apply WP.spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

local macro "capture " rewriteBody:tactic : tactic =>
  `(tactic| (refine' ⟨_, Eq.symm ?_⟩; swap; $rewriteBody; rfl))

/-- Values fitting every Rust pointer width can be evaluated without reducing the
host-dependent platform constant. Larger inputs use the original overflow check. -/
private def usizeResult (n : Nat) : Result Usize :=
  if small : n ≤ UScalar.cMax .Usize then ok (Usize.ofNat n small)
  else UScalar.tryMk .Usize n

private theorem usizeResult_eq (n : Nat) : UScalar.tryMk .Usize n = usizeResult n := by
  by_cases small : n ≤ UScalar.cMax .Usize
  · have fits : n < 2 ^ System.Platform.numBits := UScalar.bound_suffices .Usize n small
    simp [usizeResult, small, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, fits,
      Result.ofOption]
  · simp [usizeResult, small]

private theorem replay_index_add (a b : Usize) : a + b = usizeResult (a.val + b.val) :=
  usizeResult_eq _

/-- The previous seam index `seam - 1` stays below `seam`, so it fits the same width. -/
private theorem replay_index_sub (a b : Usize) :
    a - b = if a.val < b.val then fail .integerOverflow else usizeResult (a.val - b.val) := by
  change UScalar.sub a b = _
  unfold UScalar.sub
  split
  · rfl
  · rw [← usizeResult_eq]
    have fits : a.val - b.val < 2 ^ UScalarTy.numBits .Usize :=
      lt_of_le_of_lt (Nat.sub_le _ _) a.bv.isLt
    have bounded : UScalar.check_bounds .Usize (a.val - b.val) = true := by simpa using fits
    simp only [UScalar.tryMk, UScalar.tryMkOpt, bounded, _root_.dite_true, Result.ofOption]
    congr 1
    apply (UScalar.eq_equiv _ _).mpr
    change (BitVec.ofNat _ (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

private theorem bad_progress (lefts rights : Slice Usize) (patches i : Usize) :
    OnContinue (fun t => lefts.length - t.val < lefts.length - i.val)
      (first_bad_seam_loop.body lefts rights patches i) := by
  by_cases inside : i.val < lefts.length
  · obtain ⟨j, step, inc⟩ := advance i inside lefts.length_ineq
    simp only [first_bad_seam_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true, step,
      bind_tc_ok]
    repeat' first | apply onContinue_bind; intro a | split | trivial
    all_goals
      change lefts.length - j.val < lefts.length - i.val
      omega
  · simp [first_bad_seam_loop.body, UScalar.lt_equiv, inside, OnContinue]

private def badBody (lefts rights : Slice Usize) (patches i : Usize) :
    {f // f = first_bad_seam_loop.body lefts rights patches i} := by
  capture simp only [first_bad_seam_loop.body, replay_index_add, replay_index_sub]

/-- Evaluate the declaration scan over every seam. -/
def badRun (lefts rights : Slice Usize) (patches : Usize) :
    {v // v = first_bad_seam lefts rights patches} := by
  let body := fun i => (badBody lefts rights patches i).val
  refine ⟨runSteps body (lefts.length + 1) 0#usize, ?_⟩
  have eqBody : body = first_bad_seam_loop.body lefts rights patches :=
    funext fun i => (badBody lefts rights patches i).property
  rw [eqBody]
  exact steps_eq _ (fun i => lefts.length - i.val) (bad_progress lefts rights patches) _ _
    (by simp)

private theorem neighbor_progress (occurs : Slice Bool) (lefts rights : Slice Usize)
    (patch i : Usize) :
    OnContinue (fun t => rights.length - t.val < rights.length - i.val)
      (has_earlier_neighbor_loop.body occurs lefts rights patch i) := by
  by_cases inside : i.val < rights.length
  · obtain ⟨j, step, inc⟩ := advance i inside rights.length_ineq
    simp only [has_earlier_neighbor_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
      step, bind_tc_ok]
    repeat' first | apply onContinue_bind; intro a | split | trivial
    all_goals
      change rights.length - j.val < rights.length - i.val
      omega
  · simp [has_earlier_neighbor_loop.body, UScalar.lt_equiv, inside, OnContinue]

private def neighborBody (occurs : Slice Bool) (lefts rights : Slice Usize) (patch i : Usize) :
    {f // f = has_earlier_neighbor_loop.body occurs lefts rights patch i} := by
  capture simp only [has_earlier_neighbor_loop.body, replay_index_add]

/-- Evaluate the search for a declared seam into one patch. -/
def neighborRun (occurs : Slice Bool) (lefts rights : Slice Usize) (patch : Usize) :
    {v // v = has_earlier_neighbor occurs lefts rights patch} := by
  let body := fun i => (neighborBody occurs lefts rights patch i).val
  refine ⟨runSteps body (rights.length + 1) 0#usize, ?_⟩
  have eqBody : body = has_earlier_neighbor_loop.body occurs lefts rights patch :=
    funext fun i => (neighborBody occurs lefts rights patch i).property
  rw [eqBody]
  exact steps_eq _ (fun i => rights.length - i.val) (neighbor_progress occurs lefts rights patch)
    _ _ (by simp)

private theorem neighbor_eq (occurs : Slice Bool) (lefts rights : Slice Usize) (patch : Usize) :
    has_earlier_neighbor occurs lefts rights patch = (neighborRun occurs lefts rights patch).val :=
  (neighborRun occurs lefts rights patch).property.symm

private abbrev State := Bool × Usize

private theorem earlier_progress (occurs : Slice Bool) (lefts rights : Slice Usize) (s : State) :
    OnContinue (fun t => occurs.length - t.2.val < occurs.length - s.2.val)
      (earlier_neighbors_loop.body occurs lefts rights s.1 s.2) := by
  rcases s with ⟨seen, i⟩
  by_cases inside : i.val < occurs.length
  · obtain ⟨j, step, inc⟩ := advance i inside occurs.length_ineq
    simp only [earlier_neighbors_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true, step,
      bind_tc_ok]
    repeat' first | apply onContinue_bind; intro a | split | trivial
    all_goals
      change occurs.length - j.val < occurs.length - i.val
      omega
  · simp [earlier_neighbors_loop.body, UScalar.lt_equiv, inside, OnContinue]

private def earlierBody (occurs : Slice Bool) (lefts rights : Slice Usize) (s : State) :
    {f // f = earlier_neighbors_loop.body occurs lefts rights s.1 s.2} := by
  capture simp only [earlier_neighbors_loop.body, replay_index_add, neighbor_eq]

/-- Evaluate the earlier-neighbor scan on one edge's occurrence word. -/
def earlierRun (occurs : Slice Bool) (lefts rights : Slice Usize) :
    {v // v = earlier_neighbors occurs lefts rights} := by
  let body := fun s => (earlierBody occurs lefts rights s).val
  refine ⟨runSteps body (occurs.length + 1) (false, 0#usize), ?_⟩
  have eqBody : body = fun s => earlier_neighbors_loop.body occurs lefts rights s.1 s.2 :=
    funext fun s => (earlierBody occurs lefts rights s).property
  rw [eqBody]
  exact steps_eq _ (fun s => occurs.length - s.2.val) (earlier_progress occurs lefts rights) _ _
    (by simp)

/-- How a captured run ended: a returned value, an array bounds failure, or anything else. -/
private inductive Outcome (α : Type) where
  | returned (answer : α)
  | outOfBounds
  | other
  deriving DecidableEq

private def badVerdict (lefts rights : Slice Usize) (patches : Usize) :
    Outcome (Option Nat) :=
  match (badRun lefts rights patches).val with
  | ok answer => .returned (answer.map UScalar.val)
  | fail .arrayOutOfBounds => .outOfBounds
  | _ => .other

/-- The six malformed lists of `malformed_unordered_duplicate_and_out_of_range_pairs_are_refused`
on three patches, each reported at the seam that test names, and the face cycle `01, 02, 12`,
which passes. With `lefts = [0]` and an empty `rights` the scan reaches the missing `rights`
entry and fails with an array bounds error. A short `rights` word need not fail: with
`lefts = [1, 0]` and `rights = [1]` the scan returns seam `0` before reaching the gap. -/
theorem bad_execution :
    badVerdict ⟨[0#usize, 2#usize], by scalar_tac⟩ ⟨[1#usize, 1#usize], by scalar_tac⟩ 3#usize =
        .returned (some 1) ∧
      badVerdict ⟨[1#usize], by scalar_tac⟩ ⟨[1#usize], by scalar_tac⟩ 3#usize =
        .returned (some 0) ∧
      badVerdict ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩
        ⟨[1#usize, 2#usize, 3#usize], by scalar_tac⟩ 3#usize = .returned (some 2) ∧
      badVerdict ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩
        ⟨[1#usize, 1#usize, 2#usize], by scalar_tac⟩ 3#usize = .returned (some 1) ∧
      badVerdict ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩
        ⟨[2#usize, 1#usize, 2#usize], by scalar_tac⟩ 3#usize = .returned (some 1) ∧
      badVerdict ⟨[1#usize, 0#usize], by scalar_tac⟩ ⟨[2#usize, 2#usize], by scalar_tac⟩ 3#usize =
        .returned (some 1) ∧
      badVerdict ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩
        ⟨[1#usize, 2#usize, 2#usize], by scalar_tac⟩ 3#usize = .returned none ∧
      badVerdict ⟨[0#usize], by scalar_tac⟩ ⟨[], by scalar_tac⟩ 3#usize = .outOfBounds ∧
      badVerdict ⟨[1#usize, 0#usize], by scalar_tac⟩ ⟨[1#usize], by scalar_tac⟩ 3#usize =
        .returned (some 0) := by
  decide +kernel

private def earlierVerdict (occurs : Slice Bool) (lefts rights : Slice Usize) : Outcome Bool :=
  match (earlierRun occurs lefts rights).val with
  | ok answer => .returned answer
  | fail .arrayOutOfBounds => .outOfBounds
  | _ => .other

/-- With seams `02, 12`, an edge on all three patches is refused although its occurrences are
connected through patch `2`; adding `01` repairs it, as in
`a_path_through_a_later_patch_needs_the_earlier_pair`. An unmarked word passes with no seams.
With two marked patches, an empty `lefts` and `rights = [1]`, the search for patch `1` reaches the
missing `lefts` entry and fails with an array bounds error. A short `lefts` word need not fail: an
unmarked word is accepted without reading either seam word. -/
theorem earlier_execution :
    let everywhere : Slice Bool := ⟨[true, true, true], by scalar_tac⟩
    earlierVerdict everywhere ⟨[0#usize, 1#usize], by scalar_tac⟩
        ⟨[2#usize, 2#usize], by scalar_tac⟩ = .returned false ∧
      earlierVerdict everywhere ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩
        ⟨[1#usize, 2#usize, 2#usize], by scalar_tac⟩ = .returned true ∧
      earlierVerdict ⟨[false, false, false], by scalar_tac⟩ ⟨[], by scalar_tac⟩
        ⟨[], by scalar_tac⟩ = .returned true ∧
      earlierVerdict ⟨[true, true], by scalar_tac⟩ ⟨[], by scalar_tac⟩
        ⟨[1#usize], by scalar_tac⟩ = .outOfBounds ∧
      earlierVerdict ⟨[false, false], by scalar_tac⟩ ⟨[], by scalar_tac⟩
        ⟨[1#usize], by scalar_tac⟩ = .returned true := by
  dsimp only
  decide +kernel

end Max.WhitneyGraphKernelEval

/-- info: 'Max.WhitneyGraphKernelEval.badRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelEval.badRun

/-- info: 'Max.WhitneyGraphKernelEval.neighborRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelEval.neighborRun

/-- info: 'Max.WhitneyGraphKernelEval.earlierRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyGraphKernelEval.earlierRun
