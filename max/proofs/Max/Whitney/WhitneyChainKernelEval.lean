import Max.Whitney.EllipsoidCurlVerifiedChecks

/-! Kernel-reducible execution of the captured Whitney chain loops. The fuel covers
every index increment plus the final bounds test, including empty inputs. -/

namespace Max.WhitneyChainKernelEval

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel
open EllipsoidCurlVerifiedChecks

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

private abbrev State := Rational × Usize

private theorem dot_progress (left : Slice Rational) (offset stride : Usize) (right : Slice Rational)
    (s : State) : OnContinue (fun t => right.length - t.2.val < right.length - s.2.val)
      (checked_dot_loop.body left offset stride right s.1 s.2) := by
  rcases s with ⟨total, i⟩
  by_cases inside : i.val < right.length
  · obtain ⟨j, step, inc⟩ := advance i inside right.length_ineq
    simp only [checked_dot_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true, step,
      bind_tc_ok]
    repeat' first | apply onContinue_bind; intro a | split | trivial
    change right.length - j.val < right.length - i.val
    omega
  · simp [checked_dot_loop.body, UScalar.lt_equiv, inside, OnContinue]

private theorem energy_progress (gram field : Slice Rational) (s : State) :
    OnContinue (fun t => field.length - t.2.val < field.length - s.2.val)
      (energy_from_loop.body gram field field.len s.1 s.2) := by
  rcases s with ⟨total, i⟩
  by_cases inside : i.val < field.length
  · obtain ⟨j, step, inc⟩ := advance i inside field.length_ineq
    simp only [energy_from_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true, step,
      bind_tc_ok]
    repeat' first | apply onContinue_bind; intro a | split | trivial
    change field.length - j.val < field.length - i.val
    omega
  · simp [energy_from_loop.body, UScalar.lt_equiv, inside, OnContinue]

private theorem replay_add (x y : Rational) : x.add y = (Exact.addRun x y).val :=
  (Exact.addRun x y).property.symm

private theorem replay_mul (x y : Rational) : x.mul y = (Exact.mulRun x y).val :=
  (Exact.mulRun x y).property.symm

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

private theorem replay_index_mul (a b : Usize) : a * b = usizeResult (a.val * b.val) :=
  usizeResult_eq _

private def dotBody (left : Slice Rational) (offset stride : Usize) (right : Slice Rational)
    (s : State) : {f // f = checked_dot_loop.body left offset stride right s.1 s.2} := by
  capture simp only [checked_dot_loop.body, replay_mul, replay_add, replay_index_mul, replay_index_add]

/-- Evaluate the complete strided dot product, retaining every Rust and interpreter outcome. -/
def dotRun (left : Slice Rational) (offset stride : Usize) (right : Slice Rational) :
    {v // v = checked_dot left offset stride right} := by
  let body := fun s => (dotBody left offset stride right s).val
  refine ⟨runSteps body (right.length + 1) (Rational.ZERO, 0#usize), ?_⟩
  have eqBody : body = fun s => checked_dot_loop.body left offset stride right s.1 s.2 :=
    funext fun s => (dotBody left offset stride right s).property
  rw [eqBody]
  exact steps_eq _ (fun s => right.length - s.2.val) (dot_progress left offset stride right)
    _ _ (by simp)

private theorem replay_dot (left : Slice Rational) (offset stride : Usize) (right : Slice Rational) :
    checked_dot left offset stride right = (dotRun left offset stride right).val :=
  (dotRun left offset stride right).property.symm

private def energyBody (gram field : Slice Rational) (s : State) :
    {f // f = energy_from_loop.body gram field field.len s.1 s.2} := by
  capture simp only [energy_from_loop.body, replay_dot, replay_mul, replay_add, replay_index_mul, replay_index_add]

/-- Evaluate the row-major energy fold from its supplied prefix. -/
def energyRun (initial : Rational) (gram field : Slice Rational) :
    {v // v = energy_from initial gram field} := by
  let body := fun s => (energyBody gram field s).val
  refine ⟨runSteps body (field.length + 1) (initial, 0#usize), ?_⟩
  have eqBody : body = fun s => energy_from_loop.body gram field field.len s.1 s.2 :=
    funext fun s => (energyBody gram field s).property
  rw [eqBody]
  exact steps_eq _ (fun s => field.length - s.2.val) (energy_progress gram field) _ _ (by simp)

/-- Evaluate the signed stationarity comparison in the captured rational kernel. -/
def balanceRun (action work signedReaction : Rational) :
    {v // v = balanced_column action work signedReaction} := by
  capture simp only [balanced_column, replay_add]

private theorem skip_progress (word : Slice Bool) (expected : Bool) (i : Usize) :
    OnContinue (fun t => word.length - t.val < word.length - i.val)
      (skip_equal_loop.body word expected i) := by
  by_cases inside : i.val < word.length
  · obtain ⟨j, step, inc⟩ := advance i inside word.length_ineq
    simp only [skip_equal_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true, step,
      bind_tc_ok]
    apply onContinue_bind
    intro bit
    split
    · trivial
    · change word.length - j.val < word.length - i.val
      omega
  · simp [skip_equal_loop.body, UScalar.lt_equiv, inside, OnContinue]

private def skipBody (word : Slice Bool) (expected : Bool) (i : Usize) :
    {f // f = skip_equal_loop.body word expected i} := by
  capture simp only [skip_equal_loop.body, replay_index_add]

private def skipRun (word : Slice Bool) (i : Usize) (expected : Bool) :
    {v // v = skip_equal word i expected} := by
  let body := fun j => (skipBody word expected j).val
  refine ⟨runSteps body (word.length - i.val + 1) i, ?_⟩
  have eqBody : body = skip_equal_loop.body word expected :=
    funext fun j => (skipBody word expected j).property
  rw [eqBody]
  exact steps_eq _ (fun j => word.length - j.val) (skip_progress word expected) _ _ (by omega)

private theorem replay_skip (word : Slice Bool) (i : Usize) (expected : Bool) :
    skip_equal word i expected = (skipRun word i expected).val :=
  (skipRun word i expected).property.symm

/-- Evaluate the three scans on an edge's ordered support word. -/
def supportRun (word : Slice Bool) : {v // v = support_is_interval word} := by
  capture simp only [support_is_interval, replay_skip]

private def oneWord (x : Rational) : Slice Rational := ⟨[x], by scalar_tac⟩

private def isWord (result : Result (Option Rational)) (n d : Int) : Bool :=
  match result with
  | ok (some x) => x.numerator.val = n && x.denominator.val = d
  | _ => false

private def accepted (r : Result (Option Bool)) : Bool :=
  match r with
  | ok (some true) => true
  | _ => false

/-- Closed fractional operands exercise reduction, a nonzero prefix, and balance. -/
theorem fractional_execution :
    let a : Rational := ⟨3#i128, 2#i128⟩
    let b : Rational := ⟨2#i128, 3#i128⟩
    isWord (dotRun (oneWord a) 0#usize 1#usize (oneWord b)).val 1 1 ∧
      isWord (energyRun b (oneWord a) (oneWord b)).val 4 3 ∧
      accepted (balanceRun ⟨4#i128, 3#i128⟩ b b).val := by
  dsimp only
  decide +kernel

private def supportVerdict (word : Slice Bool) : Option Bool :=
  match (supportRun word).val with
  | ok answer => some answer
  | _ => none

/-- Moving the inactive owner between the two active owners changes the verdict. -/
theorem support_execution :
    supportVerdict ⟨[true, true, false], by scalar_tac⟩ = some true ∧
      supportVerdict ⟨[true, false, true], by scalar_tac⟩ = some false := by
  decide +kernel

private def checkedRefusal (r : Result (Option Rational)) : Bool :=
  match r with
  | ok none => true
  | _ => false

private def outOfBounds (r : Result (Option Rational)) : Bool :=
  match r with
  | fail .arrayOutOfBounds => true
  | _ => false

/-- A rational overflow gives a checked refusal, while an invalid address gives an
interpreter indexing error. The replay distinguishes both from a successful word. -/
theorem failure_execution :
    let hi : Rational := ⟨170141183460469231731687303715884105727#i128, 1#i128⟩
    let two : Rational := ⟨2#i128, 1#i128⟩
    checkedRefusal (dotRun (oneWord hi) 0#usize 1#usize (oneWord two)).val ∧
      outOfBounds (dotRun (oneWord hi) 1#usize 1#usize (oneWord two)).val := by
  dsimp only
  decide +kernel

end Max.WhitneyChainKernelEval

/-- info: 'Max.WhitneyChainKernelEval.dotRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelEval.dotRun

/-- info: 'Max.WhitneyChainKernelEval.energyRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelEval.energyRun

/-- info: 'Max.WhitneyChainKernelEval.supportRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelEval.supportRun

/-- info: 'Max.WhitneyChainKernelEval.balanceRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyChainKernelEval.balanceRun
