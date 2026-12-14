import Navier.Stokes3FrameInitCapture.FunsExternal

/-! Semantic controls for the reached collection interfaces, not a trajectory certificate. -/

open Aeneas Aeneas.Std Result

namespace Navier.Stokes3FrameInitCapture.ModelRegressions

set_option autoImplicit false

private def stateful : core.ops.function.FnMut Nat Nat Nat := {
  FnOnceInst := {call_once := fun _ _ => fail .panic}
  call_mut := fun state value => ok (value + state, state + 1)
}

theorem map_state_order :
    NavierStokes3ViscosityProducerCapture.core.array.Array.map stateful
      (Array.make 3#usize [10, 20, 30]) 0 =
      ok (Array.make 3#usize [10, 21, 32]) := rfl

private def firstFailure : core.ops.function.FnMut Nat Nat Nat := {
  FnOnceInst := {call_once := fun _ _ => div}
  call_mut := fun state value =>
    if state = 1 then fail .panic else
    if state = 2 then div else ok (value, state + 1)
}

theorem map_stops_at_first_outer_failure :
    NavierStokes3ViscosityProducerCapture.core.array.Array.map firstFailure
      (Array.make 3#usize [10, 20, 30]) 0 = fail .panic := rfl

theorem map_empty_ignores_callback :
    NavierStokes3ViscosityProducerCapture.core.array.Array.map firstFailure
      (Array.make 0#usize []) 2 = ok (Array.make 0#usize []) := rfl

private def innerError : core.ops.function.FnMut Nat Nat (core.result.Result Nat Unit) := {
  FnOnceInst := {call_once := fun _ _ => div}
  call_mut := fun state _ =>
    ok ((if state = 0 then .Err () else .Ok state), state + 1)
}

/-- An inner Rust Err is an array element, not an outer Aeneas failure. -/
theorem map_keeps_inner_rust_error :
    NavierStokes3ViscosityProducerCapture.core.array.Array.map innerError
      (Array.make 3#usize [10, 20, 30]) 0 =
      ok (Array.make 3#usize [.Err (), .Ok 1, .Ok 2]) := rfl

private def singleton : Array Nat 1#usize := Array.make 1#usize [17]

theorem iterator_singleton_then_exhausted :
    (do
      let iterator ← NavierStokes3ViscosityProducerCapture.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter singleton
      let (first, iterator) ← NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iterator
      let (last, _) ← NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iterator
      ok (first, last)) = ok (some 17, none) := rfl

theorem iterator_empty :
    (do
      let iterator ← NavierStokes3ViscosityProducerCapture.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter (Array.make 0#usize ([] : List Nat))
      let (value, _) ← NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iterator
      ok value) = ok none := rfl

private def divergingError : core.ops.function.FnOnce Unit Unit Nat := {
  call_once := fun _ _ => div
}

theorem some_does_not_call_error_closure :
    NavierStokes3ViscosityProducerCapture.core.option.Option.ok_or_else divergingError
      (some 9) () = ok (.Ok 9) := rfl

theorem none_calls_error_closure :
    NavierStokes3ViscosityProducerCapture.core.option.Option.ok_or_else (T := Nat)
      divergingError none () = div := rfl

theorem slice_empty_last :
    NavierStokes3ViscosityProducerCapture.core.slice.Slice.last
      (⟨[], by simp⟩ : Slice Nat) = ok none := rfl

theorem slice_singleton_last :
    NavierStokes3ViscosityProducerCapture.core.slice.Slice.last
      (⟨[17], by scalar_tac⟩ : Slice Nat) = ok (some 17) := rfl

theorem arc_immutable_value :
    NavierStokes3ViscosityProducerCapture.alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Unit
      (⟨17⟩ : NavierStokes3ViscosityProducerCapture.alloc.sync.Arc Nat) = ok 17 := rfl

end Navier.Stokes3FrameInitCapture.ModelRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.map_state_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.map_state_order

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.map_stops_at_first_outer_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.map_stops_at_first_outer_failure

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.map_empty_ignores_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.map_empty_ignores_callback

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.map_keeps_inner_rust_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.map_keeps_inner_rust_error

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.iterator_singleton_then_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.iterator_singleton_then_exhausted

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.iterator_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.iterator_empty

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.some_does_not_call_error_closure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.some_does_not_call_error_closure

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.none_calls_error_closure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.none_calls_error_closure

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.slice_empty_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.slice_empty_last

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.slice_singleton_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.slice_singleton_last

/-- info: 'Navier.Stokes3FrameInitCapture.ModelRegressions.arc_immutable_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ModelRegressions.arc_immutable_value
