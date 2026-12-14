import Navier.InitialPressure3Source.Gcd

/-! Checked small source-call controls. The failed full fixture/call-candidate
attempts remain immutable outside Git; these controls do not prove the fixture
producer or show all of its callsites satisfy rational invariants. -/
open Aeneas Aeneas.Std Result NavierInitialPressure3Source
namespace Navier.InitialPressure3Source.RationalCalls
open cartesian.stokes3.stress.patch.initial_pressure
open rational
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
def q (n d : I128) : ExactRational3 := ⟨n,d⟩

theorem scalar_div_positive (first second returned : I128)
    (positive : 0 < second.val) (value : returned.val = Int.tdiv first.val second.val) :
    first / second = ok returned := by
  obtain ⟨output,called,exactValue⟩ := IScalar.div_spec (x := first) (y := second)
    (by omega) (by omega)
  have same : output = returned := IScalar.eq_of_val_eq (exactValue.trans value.symm)
  simpa only [same] using called

@[simp] theorem scalarDiv1_1 : 1#i128 / 1#i128 = ok 1#i128 := by
  apply scalar_div_positive <;> norm_num [Int.tdiv]

@[simp] theorem scalarDiv2_1 : 2#i128 / 1#i128 = ok 2#i128 := by
  apply scalar_div_positive <;> norm_num [Int.tdiv]

@[simp] theorem scalarDiv10_1 : 10#i128 / 1#i128 = ok 10#i128 := by
  apply scalar_div_positive <;> norm_num [Int.tdiv]

@[simp] theorem scalarDiv20_1 : 20#i128 / 1#i128 = ok 20#i128 := by
  apply scalar_div_positive <;> norm_num [Int.tdiv]

@[simp] theorem scalarDiv20_10 : 20#i128 / 10#i128 = ok 2#i128 := by
  apply scalar_div_positive <;> norm_num [Int.tdiv]

@[simp] theorem scalarDiv10_10 : 10#i128 / 10#i128 = ok 1#i128 := by
  apply scalar_div_positive <;> norm_num [Int.tdiv]

@[simp] theorem gcd_1_2 : rational.gcd 1#i128 2#i128 = ok 1#i128 := by
  rw [Gcd.signed_contact _ _ (by with_unfolding_all rfl)]
  with_unfolding_all rfl

@[simp] theorem gcd_1_10 : rational.gcd 1#i128 10#i128 = ok 1#i128 := by
  rw [Gcd.signed_contact _ _ (by with_unfolding_all rfl)]
  with_unfolding_all rfl

@[simp] theorem gcd_1_20 : rational.gcd 1#i128 20#i128 = ok 1#i128 := by
  rw [Gcd.signed_contact _ _ (by with_unfolding_all rfl)]
  with_unfolding_all rfl

@[simp] theorem new_1_2 : ExactRational3.new 1#i128 2#i128 = ok (.Ok (q 1#i128 2#i128)) := by
  norm_num [ExactRational3.new,
    q,
    NavierInitialPressure3Source.core.num.I128.checked_abs,
    NavierInitialPressure3Source.core.num.I128.abs,
    NavierInitialPressure3Source.core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    IScalar.tryMk,
    IScalar.tryMkOpt,
    IScalar.check_bounds,
    IScalarTy.numBits,
    IScalar.mul,
    I128.checked_mul,
    core.num.checked_mul_IScalar,
    Option.ofResult,
    lift,
    bind_tc_ok]

@[simp] theorem new_1_20 : ExactRational3.new 1#i128 20#i128 = ok (.Ok (q 1#i128 20#i128)) := by
  norm_num [ExactRational3.new,
    q,
    NavierInitialPressure3Source.core.num.I128.checked_abs,
    NavierInitialPressure3Source.core.num.I128.abs,
    NavierInitialPressure3Source.core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    IScalar.tryMk,
    IScalar.tryMkOpt,
    IScalar.check_bounds,
    IScalarTy.numBits,
    IScalar.mul,
    I128.checked_mul,
    core.num.checked_mul_IScalar,
    Option.ofResult,
    lift,
    bind_tc_ok]

theorem multiply_control : ExactRational3.multiply (q 1#i128 10#i128) (q 1#i128 2#i128) = ok (.Ok (q 1#i128 20#i128)) := by
  norm_num [ExactRational3.multiply,
    q,
    NavierInitialPressure3Source.core.num.I128.checked_abs,
    NavierInitialPressure3Source.core.num.I128.abs,
    NavierInitialPressure3Source.core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    IScalar.tryMk,
    IScalar.tryMkOpt,
    IScalar.check_bounds,
    IScalarTy.numBits,
    IScalar.mul,
    I128.checked_mul,
    core.num.checked_mul_IScalar,
    Option.ofResult,
    lift,
    bind_tc_ok]

end Navier.InitialPressure3Source.RationalCalls
