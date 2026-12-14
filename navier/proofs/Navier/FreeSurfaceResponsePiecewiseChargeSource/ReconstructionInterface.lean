import Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords
import Navier.FreeSurfaceResponsePiecewiseChargeSource.SharedArithmetic

/-! Small finite-operation interface for independent reconstruction proofs.
Final source composition must prove `Operations` from actual emitted calls.
It is a local quantified development hypothesis, never a runtime certificate
or a final producer premise.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionInterface

open WordMeaning
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def shapeDenominator (fractional : U32) : ℚ :=
  (2 : ℚ)^(fractional.val+1) * (2520^2*93) * 2^91

theorem shapeDenominator_positive (fractional : U32) : 0 < shapeDenominator fractional := by
  unfold shapeDenominator
  positivity

def rowPolynomial {N : Usize} (value : Row N) : Polynomial ℚ :=
  ∑ i : Fin 10, Polynomial.monomial i.val (rowRational value i)

def tensorPolynomial {N : Usize} (value : Tensor N) (time : Fin 3) : Polynomial ℚ :=
  rowPolynomial (Navier.FreeSurfaceResponseDetailSource.ArrayFacts.entry value time)

def fieldPolynomial (cell : CellData) (mode : Fin 3) (phase : Fin 2)
    (transverse correction : Bool) (time : Fin 3) (element : Fin 9) : Polynomial ℚ :=
  if correction then
    dualPowers (fun t => if transverse then (cell.dual t).transverse mode phase
      else (cell.dual t).poloidal mode phase) time element
  else
    primalPowers (fun t => if transverse then (cell.states t).transverse mode phase
      else (cell.states t).poloidal mode phase) time element

structure Operations : Prop where
  decoded : ∀ (ctx : Context) (word : U64) (fractional : U32)
      (_bounded : fractional.val ≤ 256) (value : Integer 16#usize) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.decoded ctx word fractional = ok (.Ok value,next) →
      Navier.SourceProofs.Word.exponent word < 2047 ∧
      (intDenote value : ℚ) = (2 : ℚ)^fractional.val * OriginalWords.wordRational word
  shift : ∀ {N : Usize} (ctx : Context) (input : Register N) (amount : Usize)
      (value : Register N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.shift ctx input amount = ok (.Ok value,next) →
      natDenote value = natDenote input * 2^amount.val
  divide_word : ∀ {N : Usize} (ctx : Context) (input : Integer N) (divisor : U64)
      (value : Integer N) (next : Context),
    free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word ctx input divisor = ok (.Ok value,next) →
      0 < divisor.val ∧ intDenote value * (divisor.val : ℤ) = intDenote input

theorem negate_successful {N : Usize} (input output : Integer N)
    (actual : free_surface.response.residual.arithmetic.Integer.negate input = ok output) :
    intDenote output = -intDenote input := by
  have same : free_surface.response.residual.arithmetic.Integer.negate input =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.negate input := rfl
  rw [same] at actual
  have result := Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.negate_value input
  simpa only [actual,WP.spec_ok,intDenote] using result

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionInterface
