import Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning

/-! The finite arithmetic interface used by the emitted-loop proofs.

`Semantics` is an explicitly quantified local hypothesis while those proofs
are developed independently. Final source composition must construct it from
the actual emitted operations. This structure supplies no new axiom and is
not a source qualification or a caller-provided runtime certificate.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.SharedArithmetic

open WordMeaning

set_option autoImplicit false
set_option warningAsError true

structure Semantics : Prop where
  natural : ∀ (N : Usize) (ctx : Context) (word : U64) (value : Register N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.natural N ctx word = ok (.Ok value, next) → natDenote value = word.val
  add : ∀ {N : Usize} (ctx : Context) (left right value : Integer N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.add ctx left right = ok (.Ok value, next) →
      intDenote value = intDenote left + intDenote right
  subtract : ∀ {N : Usize} (ctx : Context) (left right value : Integer N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract ctx left right = ok (.Ok value, next) →
      intDenote value = intDenote left - intDenote right
  scale : ∀ {N : Usize} (ctx : Context) (input : Integer N) (word : U64)
      (value : Integer N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.scale ctx input word = ok (.Ok value, next) →
      intDenote value = intDenote input * (word.val : ℤ)
  signed_scale : ∀ {N : Usize} (ctx : Context) (input : Integer N) (word : I64)
      (value : Integer N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.signed_scale ctx input word = ok (.Ok value, next) →
      intDenote value = intDenote input * word.val
  mul : ∀ {L R : Usize} (O : Usize) (ctx : Context) (left : Integer L) (right : Integer R)
      (value : Integer O) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.mul O ctx left right = ok (.Ok value, next) →
      intDenote value = intDenote left * intDenote right
  mul_nat : ∀ {L R : Usize} (O : Usize) (ctx : Context) (left : Register L) (right : Register R)
      (value : Register O) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat O ctx left right = ok (.Ok value, next) →
      natDenote value = natDenote left * natDenote right
  word_nat : ∀ {N : Usize} (ctx : Context) (input : Register N) (word : U64)
      (value : Register N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat ctx input word = ok (.Ok value, next) →
      natDenote value = natDenote input * word.val
  widen : ∀ {N : Usize} (ctx : Context) (input : Integer N)
      (value : Integer 160#usize) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.widen ctx input = ok (.Ok value, next) → intDenote value = intDenote input
  signed : ∀ {N : Usize} (magnitude : Register N) (negative : Bool) (value : Integer N),
    free_surface.response.residual.arithmetic.Integer.signed magnitude negative = ok value →
      intDenote value = if negative then -(natDenote magnitude : ℤ) else (natDenote magnitude : ℤ)
  zero : ∀ N : Usize,
    intDenote (free_surface.response.residual.arithmetic.Integer.ZERO N) = 0
  register_zero : ∀ N : Usize, natDenote (reference.Register.ZERO N) = 0
  is_zero : ∀ {N : Usize} (value : Register N) (empty : Bool),
    reference.Register.is_zero value = ok empty → (empty = true ↔ natDenote value = 0)

end Navier.FreeSurfaceResponsePiecewiseChargeSource.SharedArithmetic
