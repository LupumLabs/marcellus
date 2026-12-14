import Navier.InitialPressure3Source.Funs

/-! Concrete model contacts and a finite, kernel-checked way to establish
successful calls of the actual emitted loop. Fuel is evidence only: a failed
finite attempt proves nothing about the original loop.
-/

open Aeneas Aeneas.Std Result NavierInitialPressure3Source

namespace Navier.InitialPressure3Source.Library

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

theorem checked_neg_min128 :
    core.num.I128.checked_neg Aeneas.Std.core.num.I128.MIN = ok none := by
  norm_num [core.num.I128.checked_neg, Aeneas.Std.core.num.I128.MIN, I128.rMin, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem checked_neg_min32 :
    core.num.I32.checked_neg Aeneas.Std.core.num.I32.MIN = ok none := by
  norm_num [core.num.I32.checked_neg, Aeneas.Std.core.num.I32.MIN, I32.rMin, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem checked_abs_min128 :
    core.num.I128.checked_abs Aeneas.Std.core.num.I128.MIN = ok none := by
  norm_num [core.num.I128.checked_abs, Aeneas.Std.core.num.I128.MIN, I128.rMin, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem abs_min128 :
    core.num.I128.abs Aeneas.Std.core.num.I128.MIN = fail .integerOverflow := by
  norm_num [core.num.I128.abs, Aeneas.Std.core.num.I128.MIN, I128.rMin, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem abs_successful (value output : I128)
    (actual : core.num.I128.abs value = ok output) :
    output.val = Int.ofNat value.val.natAbs := by
  change IScalar.tryMk .I128 (Int.ofNat value.val.natAbs) = ok output at actual
  generalize magnitude : (Int.ofNat value.val.natAbs) = m at actual ⊢
  have classified := IScalar.tryMk_eq .I128 m
  rw [actual] at classified
  exact classified.1

/-- Every successful use of our abs interpretation has the non-MIN operand
needed for agreement with both native overflow profiles. -/
theorem abs_successful_non_min (value output : I128)
    (actual : core.num.I128.abs value = ok output) :
    value.val ≠ I128.min := by
  intro atMin
  have same : value = Aeneas.Std.core.num.I128.MIN := by
    apply IScalar.eq_of_val_eq
    calc
      value.val = I128.min := atMin
      _ = Aeneas.Std.core.num.I128.MIN.val := by
        simp [Aeneas.Std.core.num.I128.MIN, I128.min_eq, I128.rMin]
  rw [same, abs_min128] at actual
  cases actual

theorem div_euclid_zero (value : I128) :
    core.num.I128.div_euclid value 0#i128 = fail .divisionByZero := by
  simp [core.num.I128.div_euclid]

theorem div_euclid_min_neg_one :
    core.num.I128.div_euclid Aeneas.Std.core.num.I128.MIN (-1)#i128 =
      fail .integerOverflow := by
  norm_num [core.num.I128.div_euclid, Aeneas.Std.core.num.I128.MIN, I128.rMin, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem rem_euclid_zero (value : I128) :
    core.num.I128.rem_euclid value 0#i128 = fail .divisionByZero := by
  simp [core.num.I128.rem_euclid]

theorem rem_euclid_min_neg_one :
    core.num.I128.rem_euclid Aeneas.Std.core.num.I128.MIN (-1)#i128 =
      fail .integerOverflow := by
  norm_num [core.num.I128.rem_euclid, Aeneas.Std.core.num.I128.MIN, I128.rMin, I128.min_eq, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem euclidean_negative_controls :
    core.num.I128.div_euclid (-7)#i128 4#i128 = ok (-2)#i128 ∧
    core.num.I128.div_euclid (-7)#i128 (-4)#i128 = ok 2#i128 ∧
    core.num.I128.rem_euclid (-7)#i128 4#i128 = ok 1#i128 ∧
    core.num.I128.rem_euclid (-7)#i128 (-4)#i128 = ok 1#i128 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [core.num.I128.div_euclid, core.num.I128.rem_euclid,
      IScalar.tryMk, IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits]

theorem u32_conversion_max :
    I128.Insts.CoreConvertFromU32.from 4294967295#u32 = ok 4294967295#i128 := by
  norm_num [I128.Insts.CoreConvertFromU32.from, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem u128_conversion_refuses :
    I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from
      170141183460469231731687303715884105728#u128 = ok (.Err ()) := by
  norm_num [I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from, IScalar.tryMk, IScalar.tryMkOpt,
    IScalar.check_bounds, IScalarTy.numBits]

theorem checked_neg_successful (value output : I128)
    (actual : core.num.I128.checked_neg value = ok (some output)) :
    output.val = -value.val := by
  have classified := IScalar.tryMkOpt_eq .I128 (-value.val)
  change ok (IScalar.tryMkOpt .I128 (-value.val)) = ok (some output) at actual
  have returned := Result.ok.inj actual
  rw [returned] at classified
  exact classified.1

theorem and_then_none {T U F : Type}
    (mapper : core.ops.function.FnOnce F T (Option U)) (closure : F) :
    core.option.Option.and_then mapper none closure = ok none := rfl

theorem and_then_some {T U F : Type}
    (mapper : core.ops.function.FnOnce F T (Option U)) (value : T) (closure : F) :
    core.option.Option.and_then mapper (some value) closure =
      mapper.call_once closure value := rfl

theorem filter_none {T P : Type}
    (predicate : core.ops.function.FnOnce P T Bool) (closure : P) :
    core.option.Option.filter predicate none closure = ok none := rfl

theorem filter_some_fail {T P : Type}
    (predicate : core.ops.function.FnOnce P T Bool) (value : T) (closure : P)
    (error : Aeneas.Std.Error) (actual : predicate.call_once closure value = fail error) :
    core.option.Option.filter predicate (some value) closure = fail error := by
  simp [core.option.Option.filter, actual]

theorem filter_some_div {T P : Type}
    (predicate : core.ops.function.FnOnce P T Bool) (value : T) (closure : P)
    (actual : predicate.call_once closure value = div) :
    core.option.Option.filter predicate (some value) closure = div := by
  simp [core.option.Option.filter, actual]

theorem map_err_ok {T E F O : Type}
    (mapper : core.ops.function.FnOnce O E F) (value : T) (closure : O) :
    core.result.Result.map_err mapper (.Ok value) closure = ok (.Ok value) := rfl

theorem map_err_error {T E F O : Type}
    (mapper : core.ops.function.FnOnce O E F) (error : E) (closure : O) :
    core.result.Result.map_err (T := T) mapper (.Err error) closure =
      (do let mapped ← mapper.call_once closure error; ok (.Err mapped)) := rfl

/-- This compatibility definition is asserted here only for the actual I128
dictionary used by the emitted equations. -/
theorem i128_max (first second : I128) :
    core.cmp.Ord.max.default Aeneas.Std.core.cmp.OrdI128 first second =
      ok (if first.val < second.val then second else first) := by
  simp [NavierInitialPressure3Source.core.cmp.Ord.max.default, Aeneas.Std.core.cmp.Ord.max.default,
    Aeneas.Std.core.cmp.Ord.max_body, Aeneas.Std.core.cmp.impls.PartialOrdI128.lt]
  split_ifs <;> rfl

def unroll {α β : Type} (body : α → Result (ControlFlow α β))
    (fuel : Nat) (state : α) : Result β :=
  let run : α → Result β :=
    Nat.rec
      (motive := fun _ => α → Result β)
      (fun _ => div)
      (fun _ next current =>
        match body current with
        | ok (.cont following) => next following
        | ok (.done output) => ok output
        | fail error => fail error
        | div => div)
      fuel
  run state

@[simp] theorem unroll_zero {α β : Type}
    (body : α → Result (ControlFlow α β)) (state : α) :
    unroll body 0 state = div := rfl

@[simp] theorem unroll_succ {α β : Type}
    (body : α → Result (ControlFlow α β)) (fuel : Nat) (state : α) :
    unroll body (fuel + 1) state =
      match body state with
      | ok (.cont following) => unroll body fuel following
      | ok (.done output) => ok output
      | fail error => fail error
      | div => div := rfl

theorem loop_of_unroll_ok {α β : Type} (body : α → Result (ControlFlow α β))
    (fuel : Nat) (state : α) (output : β)
    (actual : unroll body fuel state = ok output) : loop body state = ok output := by
  induction fuel generalizing state with
  | zero => simp [unroll] at actual
  | succ fuel ih =>
    rw [loop]
    cases called : body state with
    | fail error => simp [unroll, called] at actual
    | div => simp [unroll, called] at actual
    | ok step =>
      cases step with
      | done returned => simpa [unroll, called] using actual
      | cont next =>
        exact ih next (by simpa [unroll, called] using actual)

theorem loop_eq_unroll_of_ok {α β : Type} (body : α → Result (ControlFlow α β))
    (fuel : Nat) (state : α) (success : ok? (unroll body fuel state) = true) :
    loop body state = unroll body fuel state := by
  cases actual : unroll body fuel state with
  | fail error => simp [actual, ok?] at success
  | div => simp [actual, ok?] at success
  | ok output => exact loop_of_unroll_ok body fuel state output actual

end Navier.InitialPressure3Source.Library
