import Max.Generated.GuardFaceEulerWordSource
import Max.Generated.GuardFaceEnvelopeReplaySource

/-! Exact verdict controls for the public Euler capture, alongside the guard-face capture. -/

namespace Max.GuardFaceEulerWordSourceControls

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxGuardFaceEulerWordSource.guard_face_euler_word

set_option autoImplicit false

private def singleton (step : Step) : Slice Step := ⟨[step], by scalar_tac⟩

private def one : Ratio := ⟨1#u32, 1#u32⟩
private def zero : Ratio := ⟨0#u32, 1#u32⟩

private def kernelState : State := ⟨Array.make 3#usize [3#i64, 4#i64, 0#i64], 1#u32⟩

private def stationaryStep : Step := ⟨.Second, one, kernelState⟩

private def stationary : Word :=
  ⟨kernelState, singleton stationaryStep, one, zero⟩

private def largeState : State :=
  ⟨Array.make 3#usize [(-9223372036854775808)#i64, 0#i64, 0#i64], 4294967295#u32⟩

private def largeStepTime : Ratio := ⟨4294967295#u32, 4294967295#u32⟩

private def overflowing : Word :=
  ⟨largeState, singleton ⟨.First, largeStepTime, largeState⟩, largeStepTime, zero⟩

private theorem advance : (0#usize : Usize) + 1#usize = ok 1#usize := by
  obtain ⟨out, ran, value⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have hval : out.val = (1#usize : Usize).val := by scalar_tac
  rwa [UScalar.eq_of_val_eq hval] at ran

set_option maxRecDepth 8192 in
private theorem stationary_replay :
    replay_steps stationary.initial stationary.steps stationary.max_duration = ok (.Ok kernelState) := by
  have enter : 0#usize < Slice.len stationary.steps := by decide
  have index : Slice.index_usize stationary.steps 0#usize = ok stationaryStep := rfl
  have checked : check_step stationary.initial stationaryStep 0#usize stationary.max_duration =
      ok (.Ok ()) := by with_unfolding_all rfl
  have head : replay_steps_loop.body stationary.steps stationary.max_duration 0#usize
      stationary.initial = ok (.cont (1#usize, kernelState)) := by
    simp only [replay_steps_loop.body, if_pos enter, index, bind_tc_ok, checked, advance]
    rfl
  unfold replay_steps replay_steps_loop
  rw [loop.eq_1]
  simp only [head]
  rw [loop.eq_1]
  with_unfolding_all rfl

/-- The second-mode kernel vector passes with zero loss and multiplier zero. -/
theorem stationary_admitted : verify stationary = ok (.Ok ⟨stationary⟩) := by
  have hlen : ¬ Slice.len stationary.steps > MAX_STEPS := by with_unfolding_all decide
  have hi : stationary.initial.denominator ≠ 0#u32 := by decide
  have ht : stationary.max_duration.denominator ≠ 0#u32 := by decide
  have hr : stationary.read_multiplier.denominator ≠ 0#u32 := by decide
  have hread : check_read stationary.initial kernelState stationary.read_multiplier = ok (.Ok ()) := by
    with_unfolding_all rfl
  simp only [verify, if_neg hlen, if_neg hi, if_neg ht, if_neg hr, stationary_replay, bind_tc_ok, hread]

set_option maxRecDepth 8192 in
private theorem overflowing_replay :
    replay_steps overflowing.initial overflowing.steps overflowing.max_duration =
      ok (.Err (.StepOverflow 0#usize 0#usize)) := by
  have head : replay_steps_loop.body overflowing.steps overflowing.max_duration 0#usize
      overflowing.initial = ok (.done (.Err (.StepOverflow 0#usize 0#usize))) := by
    with_unfolding_all rfl
  unfold replay_steps replay_steps_loop
  rw [loop.eq_1]
  simp only [head]

/-- The first coordinate overflows before the stationary equality can be checked. -/
theorem overflowing_refused : verify overflowing = ok (.Err (.StepOverflow 0#usize 0#usize)) := by
  have hlen : ¬ Slice.len overflowing.steps > MAX_STEPS := by with_unfolding_all decide
  have hi : overflowing.initial.denominator ≠ 0#u32 := by decide
  have ht : overflowing.max_duration.denominator ≠ 0#u32 := by decide
  have hr : overflowing.read_multiplier.denominator ≠ 0#u32 := by decide
  simp only [verify, if_neg hlen, if_neg hi, if_neg ht, if_neg hr, overflowing_replay, bind_tc_ok]

end Max.GuardFaceEulerWordSourceControls
