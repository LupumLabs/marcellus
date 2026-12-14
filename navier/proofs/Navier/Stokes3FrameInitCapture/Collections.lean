import Navier.Stokes3ViscosityProducerCapture.FunsExternal
import Navier.Stokes3FrameInitCapture.TypesExternal

/-! Concrete collection operations for the captured frame initializer. -/

open Aeneas Aeneas.Std Result

namespace Navier.Stokes3FrameInitCapture.Collections

set_option autoImplicit false

/-- Each call receives the state returned by the preceding call. -/
def mapState {T U F : Type} (step : F → T → Result (U × F)) :
    (xs : List T) → F → Result ({ys : List U // ys.length = xs.length} × F)
  | [], state => ok (⟨[], rfl⟩, state)
  | x :: xs, state => do
    let (y, state') ← step state x
    let (ys, state'') ← mapState step xs state'
    ok (⟨y :: ys.val, congrArg Nat.succ ys.property⟩, state'')

/-- A successful sequence of actual callback calls in input order. -/
inductive Trace {T U F : Type} (step : F → T → Result (U × F)) :
    List T → F → List U → F → Prop
  | nil (state : F) : Trace step [] state [] state
  | cons {x : T} {xs : List T} {state next final : F} {y : U} {ys : List U}
      (call : step state x = ok (y, next)) (tail : Trace step xs next ys final) :
      Trace step (x :: xs) state (y :: ys) final

private theorem bindSuccessful {A B : Type} (input : Result A)
    (next : A → Result B) (out : B)
    (called : (do let value ← input; next value) = ok out) :
    ∃ value, input = ok value ∧ next value = ok out := by
  cases input with
  | ok value => exact ⟨value, rfl, called⟩
  | fail error => simp only [bind_tc_fail] at called; cases called
  | div => simp only [bind_tc_div] at called; cases called

theorem mapState_successful {T U F : Type} (step : F → T → Result (U × F))
    (xs : List T) (state : F) (out : {ys : List U // ys.length = xs.length})
    (final : F) (called : mapState step xs state = ok (out, final)) :
    Trace step xs state out.val final := by
  induction xs generalizing state final with
  | nil =>
      simp only [mapState] at called
      cases called
      exact Trace.nil state
  | cons x xs ih =>
      rw [mapState] at called
      obtain ⟨⟨y, next⟩, call, rest⟩ := bindSuccessful _ _ _ called
      obtain ⟨⟨ys, last⟩, tail, done⟩ := bindSuccessful _ _ _ rest
      cases done
      exact Trace.cons call (ih _ _ _ tail)

end Navier.Stokes3FrameInitCapture.Collections

namespace NavierStokes3ViscosityProducerCapture

set_option autoImplicit false

def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    {T : Type} {N : Usize} (array : Aeneas.Std.Array T N) :
    Result (core.array.iter.IntoIter T N) :=
  ok ⟨array, 0, Nat.zero_le _⟩

def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} {N : Usize} (iterator : core.array.iter.IntoIter T N) :
    Result (Option T × core.array.iter.IntoIter T N) :=
  if inside : iterator.position < N.val then
    let value := iterator.array.val[iterator.position]'(by
      rw [Aeneas.Std.Array.length_eq]
      exact inside)
    ok (some value, {iterator with
      position := iterator.position + 1
      bounded := by omega})
  else ok (none, iterator)

def core.array.Array.map {T F U : Type} {N : Usize}
    (ops : Aeneas.Std.core.ops.function.FnMut F T U)
    (array : Aeneas.Std.Array T N) (state : F) : Result (Aeneas.Std.Array U N) := do
  let (out, _) ← Navier.Stokes3FrameInitCapture.Collections.mapState ops.call_mut
    array.val state
  ok ⟨out.val, out.property.trans array.property⟩

def core.option.Option.ok_or_else {T E F : Type}
    (ops : Aeneas.Std.core.ops.function.FnOnce F Unit E)
    (value : Option T) (closure : F) : Result (Aeneas.Std.core.result.Result T E) :=
  match value with
  | some value => ok (.Ok value)
  | none => do
      let error ← ops.call_once closure ()
      ok (.Err error)

def core.slice.Slice.last {T : Type} (slice : Aeneas.Std.Slice T) : Result (Option T) :=
  ok slice.val.getLast?

def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref {T : Type} (_A : Type)
    (arc : alloc.sync.Arc T) : Result T :=
  ok arc.value

end NavierStokes3ViscosityProducerCapture

namespace Navier.Stokes3FrameInitCapture.Collections

set_option autoImplicit false

theorem into_iter_returns {T : Type} {N : Usize} (array : Aeneas.Std.Array T N) :
    NavierStokes3ViscosityProducerCapture.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      array = ok ⟨array, 0, Nat.zero_le _⟩ := rfl

theorem iterator_next_returns {T : Type} {N : Usize}
    (iterator : NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter T N)
    (inside : iterator.position < N.val) :
    ∃ next,
      NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
        iterator = ok (some (iterator.array.val[iterator.position]'(by
          rw [Aeneas.Std.Array.length_eq]; exact inside)), next) ∧
      next.array = iterator.array ∧ next.position = iterator.position + 1 := by
  unfold NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  simp only [dif_pos inside]
  exact ⟨_, rfl, rfl, rfl⟩

theorem iterator_exhausted {T : Type} {N : Usize}
    (iterator : NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter T N)
    (exhausted : iterator.position = N.val) :
    NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      iterator = ok (none, iterator) := by
  simp [NavierStokes3ViscosityProducerCapture.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    exhausted]

theorem array_map_successful {T F U : Type} {N : Usize}
    (ops : Aeneas.Std.core.ops.function.FnMut F T U)
    (array : Aeneas.Std.Array T N) (state : F) (out : Aeneas.Std.Array U N)
    (called : NavierStokes3ViscosityProducerCapture.core.array.Array.map ops array state = ok out) :
    ∃ final, Trace ops.call_mut array.val state out.val final := by
  rw [NavierStokes3ViscosityProducerCapture.core.array.Array.map] at called
  obtain ⟨⟨values, final⟩, calls, done⟩ := bindSuccessful _ _ _ called
  cases done
  exact ⟨final, mapState_successful _ _ _ _ _ calls⟩

theorem option_some_lazy {T E F : Type}
    (ops : Aeneas.Std.core.ops.function.FnOnce F Unit E) (value : T) (closure : F) :
    NavierStokes3ViscosityProducerCapture.core.option.Option.ok_or_else ops
      (some value) closure = ok (.Ok value) := rfl

theorem option_none_calls {T E F : Type}
    (ops : Aeneas.Std.core.ops.function.FnOnce F Unit E) (closure : F) :
    NavierStokes3ViscosityProducerCapture.core.option.Option.ok_or_else (T := T) ops
      none closure = (do let error ← ops.call_once closure (); ok (.Err error)) := rfl

theorem slice_last_returns {T : Type} (slice : Aeneas.Std.Slice T) :
    NavierStokes3ViscosityProducerCapture.core.slice.Slice.last slice =
      ok slice.val.getLast? := rfl

theorem arc_deref_returns {T : Type} (A : Type)
    (arc : NavierStokes3ViscosityProducerCapture.alloc.sync.Arc T) :
    NavierStokes3ViscosityProducerCapture.alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref A arc =
      ok arc.value := rfl

end Navier.Stokes3FrameInitCapture.Collections

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.mapState_successful' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.mapState_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.into_iter_returns' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.into_iter_returns

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.iterator_next_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.iterator_next_returns

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.iterator_exhausted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.iterator_exhausted

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.array_map_successful' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.array_map_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.option_some_lazy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.option_some_lazy

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.option_none_calls' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.option_none_calls

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.slice_last_returns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.slice_last_returns

/-- info: 'Navier.Stokes3FrameInitCapture.Collections.arc_deref_returns' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Collections.arc_deref_returns
