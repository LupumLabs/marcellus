import Max.Generated.WhitneyTreeSource

/-! Kernel-reducible execution of the captured Whitney tree scans. The fuel covers every
index increment plus the final bounds test, including empty inputs. -/

namespace Max.WhitneyTreeKernelEval

open Aeneas Aeneas.Std Result ControlFlow
open MaxWhitneyTreeSource.patch_curl.tree.kernel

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

/-- The parent index `patch - 1` stays below `patch`, so it fits the same width. -/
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

private theorem late_progress (parents : Slice Usize) (i : Usize) :
    OnContinue (fun t => parents.length - t.val < parents.length - i.val)
      (first_late_parent_loop.body parents i) := by
  by_cases inside : i.val < parents.length
  · obtain ⟨j, step, inc⟩ := advance i inside parents.length_ineq
    simp only [first_late_parent_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true]
    apply onContinue_bind
    intro parent
    split
    · apply onContinue_bind
      intro _
      trivial
    · rw [step]
      change parents.length - j.val < parents.length - i.val
      omega
  · simp [first_late_parent_loop.body, UScalar.lt_equiv, inside, OnContinue]

private def lateBody (parents : Slice Usize) (i : Usize) :
    {f // f = first_late_parent_loop.body parents i} := by
  capture simp only [first_late_parent_loop.body, replay_index_add]

/-- Evaluate the parent-order scan over every nonroot patch. -/
def lateRun (parents : Slice Usize) : {v // v = first_late_parent parents} := by
  let body := fun i => (lateBody parents i).val
  refine ⟨runSteps body (parents.length + 1) 0#usize, ?_⟩
  have eqBody : body = first_late_parent_loop.body parents :=
    funext fun i => (lateBody parents i).property
  rw [eqBody]
  exact steps_eq _ (fun i => parents.length - i.val) (late_progress parents) _ _ (by simp)

private abbrev State := I32 × Usize

private theorem tops_progress (parents : Slice Usize) (occurs : Slice Bool) (s : State) :
    OnContinue (fun t => occurs.length - t.2.val < occurs.length - s.2.val)
      (tops_at_most_one_loop.body parents occurs s.1 s.2) := by
  rcases s with ⟨tops, i⟩
  by_cases inside : i.val < occurs.length
  · obtain ⟨j, step, inc⟩ := advance i inside occurs.length_ineq
    simp only [tops_at_most_one_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true, step,
      bind_tc_ok]
    repeat' first | apply onContinue_bind; intro a | split | trivial
    change occurs.length - j.val < occurs.length - i.val
    omega
  · simp [tops_at_most_one_loop.body, UScalar.lt_equiv, inside, OnContinue]

private def topsBody (parents : Slice Usize) (occurs : Slice Bool) (s : State) :
    {f // f = tops_at_most_one_loop.body parents occurs s.1 s.2} := by
  capture simp only [tops_at_most_one_loop.body, replay_index_add, replay_index_sub]

/-- Evaluate the one-pass top count on an edge's ordered occurrence word. -/
def topsRun (parents : Slice Usize) (occurs : Slice Bool) :
    {v // v = tops_at_most_one parents occurs} := by
  let body := fun s => (topsBody parents occurs s).val
  have eqBody : body = fun s => tops_at_most_one_loop.body parents occurs s.1 s.2 :=
    funext fun s => (topsBody parents occurs s).property
  refine ⟨do
    let tops ← runSteps body (occurs.length + 1) (0#i32, 0#usize)
    ok (tops <= 1#i32), ?_⟩
  rw [eqBody, steps_eq _ (fun s => occurs.length - s.2.val) (tops_progress parents occurs) _ _
    (by simp)]
  rfl

private def lateVerdict (parents : Slice Usize) : Option (Option Nat) :=
  match (lateRun parents).val with
  | ok answer => some (answer.map UScalar.val)
  | _ => none

/-- A self-parent and a later parent are reported at their own patch. -/
theorem late_execution :
    lateVerdict ⟨[0#usize, 1#usize, 1#usize], by scalar_tac⟩ = some none ∧
      lateVerdict ⟨[0#usize, 2#usize, 1#usize], by scalar_tac⟩ = some (some 2) ∧
      lateVerdict ⟨[1#usize], by scalar_tac⟩ = some (some 1) := by
  decide +kernel

private def topsVerdict (parents : Slice Usize) (occurs : Slice Bool) : Option Bool :=
  match (topsRun parents occurs).val with
  | ok answer => some answer
  | _ => none

/-- A word covering two siblings without their parent has two tops. -/
theorem tops_execution :
    let parents : Slice Usize := ⟨[0#usize, 1#usize, 1#usize], by scalar_tac⟩
    topsVerdict parents ⟨[false, true, true, true], by scalar_tac⟩ = some true ∧
      topsVerdict parents ⟨[false, false, true, true], by scalar_tac⟩ = some false ∧
      topsVerdict parents ⟨[false, false, false, false], by scalar_tac⟩ = some true := by
  dsimp only
  decide +kernel

end Max.WhitneyTreeKernelEval

/-- info: 'Max.WhitneyTreeKernelEval.lateRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelEval.lateRun

/-- info: 'Max.WhitneyTreeKernelEval.topsRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTreeKernelEval.topsRun
