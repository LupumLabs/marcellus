import Navier.FreeSurfaceResponsePiecewiseChargeSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic
import Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic

/-! Exact body equalities to the already qualified canonical arithmetic.
These equalities inspect the emitted helper bodies; they do not assume fit.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticCalls

open WordMeaning

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem natural_call (N : Usize) (word : U64) :
    free_surface.response.residual.arithmetic.natural N word =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.natural N word := rfl

theorem add_call {N : Usize} (left right : Integer N) :
    free_surface.response.residual.arithmetic.Integer.add left right =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.add left right := rfl

theorem subtract_call {N : Usize} (left right : Integer N) :
    free_surface.response.residual.arithmetic.Integer.subtract left right =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.subtract left right := rfl

theorem scale_call {N : Usize} (value : Integer N) (word : U64) :
    free_surface.response.residual.arithmetic.Integer.scale_word value word =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.scale_word value word := rfl

theorem signed_call {N : Usize} (value : Register N) (negative : Bool) :
    free_surface.response.residual.arithmetic.Integer.signed value negative =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.signed value negative := rfl

theorem zero_call (N : Usize) :
    free_surface.response.residual.arithmetic.Integer.ZERO N =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.ZERO N := by
  unfold free_surface.response.residual.arithmetic.Integer.ZERO
    NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.ZERO
    reference.Register.ZERO NavierFreeSurfaceResponseSurfaceNormalSource.reference.Register.ZERO
  rfl

theorem register_zero_call (N : Usize) :
    reference.Register.ZERO N = NavierArithmeticSource.reference.Register.ZERO N := by
  unfold reference.Register.ZERO NavierArithmeticSource.reference.Register.ZERO
  rfl

theorem negate_call {N : Usize} (value : Integer N) :
    free_surface.response.residual.arithmetic.Integer.negate value =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.negate value := rfl

theorem widen_call {N : Usize} (O : Usize) (value : Integer N) :
    free_surface.response.residual.arithmetic.Integer.widen O value =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.Integer.widen O value := rfl

theorem word_nat_call {N : Usize} (value : Register N) (word : U64) :
    free_surface.response.residual.arithmetic.mul_word value word =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.mul_word value word := rfl

theorem mul_nat_call {L R : Usize} (O : Usize) (left : Register L) (right : Register R) :
    free_surface.response.residual.arithmetic.multiply O left right =
      NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.multiply O left right := by
  unfold free_surface.response.residual.arithmetic.multiply
    NavierFreeSurfaceResponseSurfaceNormalSource.free_surface.response.residual.arithmetic.multiply
    reference.Register.ZERO NavierFreeSurfaceResponseSurfaceNormalSource.reference.Register.ZERO
  rfl

theorem mul_call {L R : Usize} (O : Usize) (left : Integer L) (right : Integer R) :
    free_surface.response.residual.arithmetic.Integer.multiply O left right =
      NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.residual.arithmetic.Integer.multiply O left right := by
  unfold free_surface.response.residual.arithmetic.Integer.multiply
    NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.residual.arithmetic.Integer.multiply
    free_surface.response.residual.arithmetic.multiply
    NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.residual.arithmetic.multiply
    reference.Register.ZERO NavierFreeSurfaceResponseDetailBoundSource.reference.Register.ZERO
  rfl

theorem is_zero_call {N : Usize} (value : Register N) :
    reference.Register.is_zero value =
      NavierFreeSurfaceResponseResidualSource.reference.Register.is_zero value := rfl

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticCalls
