import Max.BackwardEuler.BackwardEulerWordCaptureResidue

/-! # Exact overflow replay for the extracted backward Euler verifier -/

namespace Max.BackwardEulerWordSourceControls

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWordSource.euler_word
open Max.BackwardEulerWordCapture (RowIdentity residue_row_identity_exact)

set_option autoImplicit false
set_option maxRecDepth 8192

private def largeState : State :=
  ⟨⟨[9223372036854775807#i64], by scalar_tac⟩, 4294967295#u32⟩

private def header : StepHeader :=
  ⟨4294967295#u32, ⟨4294967295#u32, 4294967295#u32⟩, 4294967295#u32⟩

private def fixture (a : I64) : Word :=
  ⟨largeState, ⟨[header], by scalar_tac⟩, ⟨[a], by scalar_tac⟩, largeState.numerators⟩

private def submittedStep (a : I64) : Step :=
  ⟨⟨(fixture a).generators, header.generator_denominator⟩, header.duration, largeState⟩

private abbrev Verdict := core.result.Result Unit MaxBackwardEulerWordSource.euler_word.Error

private def nextTick (r : Verdict) : ControlFlow Usize Verdict :=
  match r with | .Ok _ => .cont 1#usize | .Err _ => .done r

private def admission (a : I64) (r : Verdict) :
    core.result.Result Admitted MaxBackwardEulerWordSource.euler_word.Error :=
  match r with | .Ok _ => .Ok ⟨fixture a, largeState⟩ | .Err e => .Err e

private theorem mul_usize (i j k : Usize) (value : i.val * j.val = k.val) : i * j = ok k := by
  obtain ⟨out, ran, val⟩ := spec_imp_exists (Usize.mul_spec (x := i) (y := j) (by
    rw [value]
    scalar_tac))
  rwa [UScalar.eq_of_val_eq (val.trans value)] at ran

private theorem zero_add_one : (0#usize : Usize) + 1#usize = ok 1#usize := by
  obtain ⟨out, ran, value⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have hval : out.val = (1#usize : Usize).val := by scalar_tac
  rwa [UScalar.eq_of_val_eq hval] at ran

private theorem checked_overflows (a : I64) :
    checked_row_identity largeState (submittedStep a) 0#usize = ok none := by
  have denominator : UScalar.hcast .I128 4294967295#u32 = 4294967295#i128 := by
    with_unfolding_all rfl
  have read : largeState.numerators.index_usize 0#usize = ok 9223372036854775807#i64 := by
    with_unfolding_all rfl
  have current : IScalar.cast .I128 9223372036854775807#i64 = 9223372036854775807#i128 := by
    with_unfolding_all rfl
  have scale : (4294967295#i128 : I128) * 4294967295#i128 = ok 18446744065119617025#i128 := by
    with_unfolding_all rfl
  have scaled : (9223372036854775807#i128 : I128) * 4294967295#i128 =
      ok 39614081247908796755622232065#i128 := by with_unfolding_all rfl
  have overflow : I128.checked_mul 39614081247908796755622232065#i128
      18446744065119617025#i128 = none := by with_unfolding_all rfl
  simp only [checked_row_identity, lift, bind_tc_ok, submittedStep, header,
    show largeState.denominator = 4294967295#u32 by rfl, denominator, scale, read, current, scaled, overflow]

private theorem step_of_coordinate {a : I64} {r : Verdict}
    (coordinate : check_step_coordinate largeState (submittedStep a) 0#usize 0#usize = ok r) :
    check_step largeState (submittedStep a) 0#usize = ok r := by
  let tick := check_step_loop.body largeState.numerators largeState.denominator
    (fixture a).generators header.generator_denominator header.duration.numerator
    header.duration.denominator largeState.numerators largeState.denominator 0#usize 1#usize
  have first : tick 0#usize = ok (nextTick r) := by
    have inside : (0#usize : Usize) < 1#usize := by decide
    simp only [tick, check_step_loop.body, if_pos inside]
    change (do let _ ← check_step_coordinate largeState (submittedStep a) 0#usize 0#usize; _) = _
    rw [coordinate, bind_tc_ok]
    cases r <;> simp [nextTick, zero_add_one]
  have last : tick 1#usize = ok (.done (.Ok ())) := by with_unfolding_all rfl
  with_unfolding_all change loop tick 0#usize = _
  rw [loop.eq_1, first]
  cases r with
  | Ok value => cases value; change loop tick 1#usize = ok (.Ok ()); rw [loop.eq_1, last]
  | Err _ => rfl

private theorem block_start (a : Slice I64) (h : a.val.length = 1) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I64) a
      {start := 0#usize, «end» := 1#usize} = ok a := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have fits : (0#usize : Usize) ≤ 1#usize ∧ (1#usize : Usize).val ≤ a.val.length := by scalar_tac
  change (if (0#usize : Usize) ≤ 1#usize ∧ (1#usize : Usize).val ≤ a.val.length then _ else _) = _
  rw [if_pos fits]
  congr 1
  apply Subtype.ext
  simp [List.slice, h]

private theorem endpoint_run (a : I64) :
    endpoint (fixture a) 1#usize 0#usize header.next_denominator = ok largeState := by
  have zero_mul : (0#usize : Usize) * 1#usize = ok 0#usize := mul_usize _ _ _ (by decide)
  simp only [endpoint, zero_mul, bind_tc_ok, zero_add_one, block_start (fixture a).endpoints rfl]
  rfl

private theorem check_at_run {a : I64} {r : Verdict}
    (step : check_step largeState (submittedStep a) 0#usize = ok r) :
    check_at (fixture a) 1#usize 1#usize 0#usize = ok r := by
  have current : state_after (fixture a) 1#usize 0#usize = ok largeState := rfl
  have stepIndex : (fixture a).steps.index_usize 0#usize = ok header := by with_unfolding_all rfl
  have zero_mul : (0#usize : Usize) * 1#usize = ok 0#usize := mul_usize _ _ _ (by decide)
  simpa only [check_at, current, bind_tc_ok, stepIndex, zero_mul, zero_add_one,
    block_start (fixture a).generators rfl, endpoint_run, submittedStep] using step

private theorem verify_fixture {a : I64} {r : Verdict}
    (coordinate : check_step_coordinate largeState (submittedStep a) 0#usize 0#usize = ok r) :
    verify (fixture a) = ok (admission a r) := by
  let w := fixture a
  let tick := replay_steps_loop.body w.initial.numerators w.initial.denominator
    w.steps w.generators w.endpoints 1#usize 1#usize
  have first : tick 0#usize = ok (nextTick r) := by
    have inside : (0#usize : Usize) < w.steps.len := by change (0 : ℕ) < 1; decide
    simp only [tick, replay_steps_loop.body, if_pos inside]
    change (do let _ ← check_at w 1#usize 1#usize 0#usize; _) = _
    rw [check_at_run (step_of_coordinate coordinate), bind_tc_ok]
    cases r <;> simp [nextTick, zero_add_one]
  have last : tick 1#usize = ok (.done (.Ok ())) := by with_unfolding_all rfl
  have replay : replay_steps w 1#usize 1#usize = ok r := by
    change loop tick 0#usize = _
    rw [loop.eq_1, first]
    cases r with
    | Ok value => cases value; change loop tick 1#usize = ok (.Ok ()); rw [loop.eq_1, last]
    | Err _ => rfl
  have terminal : state_after w 1#usize 1#usize = ok largeState := by
    have previous : (1#usize : Usize) - 1#usize = ok 0#usize := by with_unfolding_all rfl
    have stepIndex : w.steps.index_usize 0#usize = ok header := by with_unfolding_all rfl
    simp [state_after, previous, stepIndex, endpoint_run, w]
  have one_mul : (1#usize : Usize) * 1#usize = ok 1#usize := mul_usize _ _ _ (by decide)
  have dimension : w.initial.numerators.len = 1#usize := UScalar.eq_of_val_eq rfl
  have count : w.steps.len = 1#usize := UScalar.eq_of_val_eq rfl
  have generators : w.generators.len = 1#usize := UScalar.eq_of_val_eq rfl
  have endpoints : w.endpoints.len = 1#usize := UScalar.eq_of_val_eq rfl
  have limitDim : ¬ (1#usize : Usize) > MAX_DIMENSION := by with_unfolding_all decide
  have limitSteps : ¬ (1#usize : Usize) > MAX_STEPS := by with_unfolding_all decide
  have positive : w.initial.denominator ≠ 0#u32 := by change 4294967295#u32 ≠ 0#u32; decide
  change verify w = _
  cases r <;> simp [verify, dimension, count, generators, endpoints, limitDim, limitSteps, positive, one_mul,
    replay, terminal, admission, w]

private theorem fixture_residue_exact (a : I64) :
    ∃ test : Bool, residue_row_identity largeState (submittedStep a) 0#usize = ok test ∧
      (test = true ↔ RowIdentity 1 largeState (submittedStep a) 0) :=
  residue_row_identity_exact (by change (1 : ℕ) ≤ 32; decide) (by decide)
    (by change (0 : ℕ) < 1; decide) rfl

private theorem checked_fixture_identity (a : I64)
    (h : RowIdentity 1 largeState (submittedStep a) 0) :
    check_step_coordinate largeState (submittedStep a) 0#usize 0#usize = ok (.Ok ()) := by
  obtain ⟨test, run, exactness⟩ := fixture_residue_exact a
  cases exactness.mpr h
  simp only [check_step_coordinate, checked_overflows, bind_tc_ok, run, if_true]

/-- The exact stationary step with large denominators is admitted after the
checked left product overflows. -/
theorem overflowing_admitted : verify (fixture 0#i64) = ok (.Ok ⟨fixture 0#i64, largeState⟩) := by
  apply verify_fixture (checked_fixture_identity 0#i64 ?_)
  unfold RowIdentity
  rw [Finset.sum_range_one]
  with_unfolding_all decide

/-- Giving the same step a nonzero generator makes its residual nonzero. -/
theorem overflowing_mismatch_refused : verify (fixture 1#i64) = ok (.Err (.StepIdentity 0#usize 0#usize)) := by
  apply verify_fixture (r := .Err (.StepIdentity 0#usize 0#usize))
  have wrong : ¬ RowIdentity 1 largeState (submittedStep 1#i64) 0 := by
    unfold RowIdentity
    rw [Finset.sum_range_one]
    with_unfolding_all decide
  obtain ⟨test, run, exactness⟩ := fixture_residue_exact 1#i64
  cases test with
  | false =>
    simp only [check_step_coordinate, checked_overflows, bind_tc_ok, run, Bool.false_eq_true, if_false]
  | true => exact (wrong (exactness.mp rfl)).elim

/-- info: 'Max.BackwardEulerWordSourceControls.overflowing_admitted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms overflowing_admitted

/-- info: 'Max.BackwardEulerWordSourceControls.overflowing_mismatch_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms overflowing_mismatch_refused

end Max.BackwardEulerWordSourceControls
