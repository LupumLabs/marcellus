import Navier.QuarticSource.Funs
import Navier.Arithmetic.Signed

/-! Definitional correspondence of the freshly emitted generic arithmetic calls.
No quartic product, row evaluation or square exactness is assumed here. -/

open Aeneas Aeneas.Std Result

namespace Navier.SourceProofs.Arithmetic.QuarticShared

set_option autoImplicit false

theorem nonnegative_decoder (word : Std.U64) :
    NavierQuarticSource.binary64.Nonnegative.from_bits word =
      NavierArithmeticSource.binary64.Nonnegative.from_bits word := rfl

theorem parts (value : NavierQuarticSource.binary64.Nonnegative) :
    NavierQuarticSource.binary64.Nonnegative.parts value =
      NavierArithmeticSource.binary64.Nonnegative.parts value := rfl

theorem finite_decoder (word : Std.U64) :
    NavierQuarticSource.binary64.Finite.from_bits word =
      NavierArithmeticSource.binary64.Finite.from_bits word := rfl

theorem finite_zero : NavierQuarticSource.binary64.Finite.ZERO =
    NavierArithmeticSource.binary64.Finite.ZERO := by
  unfold NavierQuarticSource.binary64.Finite.ZERO NavierArithmeticSource.binary64.Finite.ZERO
  rfl

theorem clone {N : Std.Usize} (value : NavierQuarticSource.reference.Register N) :
    NavierQuarticSource.reference.Register.Insts.CoreCloneClone.clone value =
      NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone value := rfl

theorem zero (N : Std.Usize) :
    NavierQuarticSource.reference.Register.ZERO N = NavierArithmeticSource.reference.Register.ZERO N := by
  unfold NavierQuarticSource.reference.Register.ZERO NavierArithmeticSource.reference.Register.ZERO
  rfl

theorem from_limbs {N : Std.Usize} (words : Array Std.U64 N) :
    NavierQuarticSource.reference.Register.from_limbs words =
      NavierArithmeticSource.reference.Register.from_limbs words := rfl

theorem addition {N : Std.Usize} (left right : NavierQuarticSource.reference.Register N) :
    NavierQuarticSource.reference.Register.overflowing_add left right =
      NavierArithmeticSource.reference.Register.overflowing_add left right := rfl

theorem multiplication {N : Std.Usize} (value : NavierQuarticSource.reference.Register N) (factor : Std.U64) :
    NavierQuarticSource.reference.Register.mul_word value factor =
      NavierArithmeticSource.reference.Register.mul_word value factor := rfl

theorem shifted_limb {N : Std.Usize} (value : NavierQuarticSource.reference.Register N) (shift index : Std.Usize) :
    NavierQuarticSource.reference.Register.shifted_limb value shift index =
      NavierArithmeticSource.reference.Register.shifted_limb value shift index := rfl

theorem comparison {N : Std.Usize} (left right : NavierQuarticSource.reference.Register N) :
    NavierQuarticSource.reference.Register.compare left right =
      NavierArithmeticSource.reference.Register.compare left right := rfl

theorem subtraction {N : Std.Usize} (left right : NavierQuarticSource.reference.Register N) :
    NavierQuarticSource.reference.Register.subtract left right =
      NavierArithmeticSource.reference.Register.subtract left right := rfl

theorem quartic_error_nonfinite (term factor : Std.Usize) :
    read_discriminant (NavierQuarticSource.reference.quartic.Error.Nonfinite term factor) = 0#isize := rfl

theorem quartic_error_capacity :
    read_discriminant NavierQuarticSource.reference.quartic.Error.Capacity = 1#isize := rfl

theorem squares_error_limit :
    read_discriminant NavierQuarticSource.reference.quartic_squares.Error.RowLimit = 0#isize := rfl

theorem squares_error_capacity :
    read_discriminant NavierQuarticSource.reference.quartic_squares.Error.Capacity = 1#isize := rfl

end Navier.SourceProofs.Arithmetic.QuarticShared
