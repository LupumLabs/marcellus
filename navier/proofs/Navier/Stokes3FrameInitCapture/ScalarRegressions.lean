import Navier.Stokes3FrameInitCapture.Scalar

/-! Scalar model controls at the machine-word boundaries and both divisor signs. -/

open Aeneas Aeneas.Std Result Error
open NavierStokes3ViscosityProducerCapture

namespace Navier.Stokes3FrameInitCapture.ScalarRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem widening_zero :
    I64.Insts.CoreConvertFromU32.from 0#u32 = ok 0#i64 ∧
      I128.Insts.CoreConvertFromU64.from 0#u64 = ok 0#i128 := by
  constructor <;>
    norm_num [I64.Insts.CoreConvertFromU32.from, I128.Insts.CoreConvertFromU64.from,
      IScalar.tryMk, IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits, Result.ofOption]

theorem widening_unsigned_maxima :
    I64.Insts.CoreConvertFromU32.from 4294967295#u32 = ok 4294967295#i64 ∧
      I128.Insts.CoreConvertFromU64.from 18446744073709551615#u64 =
        ok 18446744073709551615#i128 := by
  constructor <;>
    norm_num [I64.Insts.CoreConvertFromU32.from, I128.Insts.CoreConvertFromU64.from,
      IScalar.tryMk, IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits, Result.ofOption]

theorem checked_neg_min :
    core.num.I64.checked_neg Aeneas.Std.core.num.I64.MIN = ok none := by
  norm_num [core.num.I64.checked_neg, Aeneas.Std.core.num.I64.MIN, I64.rMin,
    IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits]

theorem checked_neg_other_edges :
    core.num.I64.checked_neg 0#i64 = ok (some 0#i64) ∧
      core.num.I64.checked_neg (-1)#i64 = ok (some 1#i64) ∧
      core.num.I64.checked_neg 9223372036854775807#i64 =
        ok (some (-9223372036854775807)#i64) := by
  repeat' constructor <;>
    norm_num [core.num.I64.checked_neg, IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits]

theorem unsigned_abs_signed_minima :
    core.num.I64.unsigned_abs Aeneas.Std.core.num.I64.MIN = ok 9223372036854775808#u64 ∧
      core.num.I32.unsigned_abs Aeneas.Std.core.num.I32.MIN = ok 2147483648#u32 := by
  constructor <;> rfl

theorem unsigned_abs_other_edges :
    core.num.I64.unsigned_abs 9223372036854775807#i64 = ok 9223372036854775807#u64 ∧
      core.num.I32.unsigned_abs 2147483647#i32 = ok 2147483647#u32 ∧
      core.num.I64.unsigned_abs (-7)#i64 = ok 7#u64 ∧
      core.num.I32.unsigned_abs 0#i32 = ok 0#u32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [core.num.I64.unsigned_abs, core.num.I32.unsigned_abs] <;>
    apply UScalar.eq_of_val_eq <;> rfl

theorem rem_euclid_all_signs :
    core.num.I128.rem_euclid 7#i128 4#i128 = ok 3#i128 ∧
      core.num.I128.rem_euclid (-7)#i128 4#i128 = ok 1#i128 ∧
      core.num.I128.rem_euclid 7#i128 (-4)#i128 = ok 3#i128 ∧
      core.num.I128.rem_euclid (-7)#i128 (-4)#i128 = ok 1#i128 := by
  repeat' constructor <;>
    norm_num [core.num.I128.rem_euclid, I128.min_eq,
      IScalar.tryMk, IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits, Result.ofOption]

theorem rem_euclid_zero_divisor (value : I128) :
    core.num.I128.rem_euclid value 0#i128 = fail divisionByZero :=
  Scalar.rem_euclid_zero value

theorem rem_euclid_min_neg_one :
    core.num.I128.rem_euclid Aeneas.Std.core.num.I128.MIN (-1)#i128 = fail integerOverflow :=
  Scalar.rem_euclid_min_neg_one

theorem rem_euclid_min_divisor :
    core.num.I128.rem_euclid (-1)#i128 Aeneas.Std.core.num.I128.MIN =
      ok 170141183460469231731687303715884105727#i128 ∧
      core.num.I128.rem_euclid Aeneas.Std.core.num.I128.MIN Aeneas.Std.core.num.I128.MIN =
        ok 0#i128 := by
  constructor <;>
    norm_num [core.num.I128.rem_euclid, Aeneas.Std.core.num.I128.MIN, I128.rMin, I128.min_eq,
      IScalar.tryMk, IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits, Result.ofOption]

theorem abs_min :
    core.num.I128.abs Aeneas.Std.core.num.I128.MIN = fail integerOverflow := by
  norm_num [core.num.I128.abs, Aeneas.Std.core.num.I128.MIN, I128.rMin,
    IScalar.tryMk, IScalar.tryMkOpt, IScalar.check_bounds, IScalarTy.numBits, Result.ofOption]

theorem abs_other_edges :
    core.num.I128.abs 0#i128 = ok 0#i128 ∧
      core.num.I128.abs (-7)#i128 = ok 7#i128 ∧
      core.num.I128.abs 170141183460469231731687303715884105727#i128 =
        ok 170141183460469231731687303715884105727#i128 ∧
      core.num.I128.abs (-170141183460469231731687303715884105727)#i128 =
        ok 170141183460469231731687303715884105727#i128 := by
  repeat' constructor <;>
    norm_num [core.num.I128.abs, IScalar.tryMk, IScalar.tryMkOpt,
      IScalar.check_bounds, IScalarTy.numBits, Result.ofOption]

end Navier.Stokes3FrameInitCapture.ScalarRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.widening_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.widening_zero

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.widening_unsigned_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.widening_unsigned_maxima

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.checked_neg_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.checked_neg_min

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.checked_neg_other_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.checked_neg_other_edges

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.unsigned_abs_signed_minima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.unsigned_abs_signed_minima

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.unsigned_abs_other_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.unsigned_abs_other_edges

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_all_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_all_signs

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_zero_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_zero_divisor

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_min_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_min_neg_one

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_min_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.rem_euclid_min_divisor

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.abs_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.abs_min

/-- info: 'Navier.Stokes3FrameInitCapture.ScalarRegressions.abs_other_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ScalarRegressions.abs_other_edges
