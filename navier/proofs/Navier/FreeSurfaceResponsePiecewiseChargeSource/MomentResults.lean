import Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Moments

/-! Actual emitted moment returns with the arithmetic interface discharged.
No caller supplies arithmetic or a moment identity to these theorems.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentResults

open WordMeaning
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true

theorem time_square_successful (ctx : Context) (input : TimeValues)
    (output : Register 160#usize) (next : Context)
    (actual : polynomial.time_square ctx input = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartMoments.timeSquare (timeRational input) :=
  Moments.time_square_successful ArithmeticFacts.verified ctx input output next actual

theorem square_successful (ctx : Context) (input : Flux) (element : Usize)
    (inside : element.val < 9) (output : Register 160#usize) (next : Context)
    (actual : polynomial.square ctx input element = ok (.Ok output,next)) :
    (natDenote output : ℚ) = (ChartMoments.widthWord ⟨element.val,inside⟩ : ℚ) *
      ChartMoments.nativeSquare (tensorRational input) :=
  Moments.square_successful ArithmeticFacts.verified ctx input element inside output next actual

theorem time_square_normalized (ctx : Context) (input : TimeValues)
    (output : Register 160#usize) (next : Context)
    (actual : polynomial.time_square ctx input = ok (.Ok output,next)) :
    (natDenote output : ℚ) / 540 = scalarTimeMoment (timeRational input) := by
  rw [time_square_successful ctx input output next actual]
  exact ChartMoments.time_square_normalized (timeRational input)

theorem square_normalized (ctx : Context) (input : Flux) (element : Usize)
    (inside : element.val < 9) (output : Register 160#usize) (next : Context)
    (actual : polynomial.square ctx input element = ok (.Ok output,next)) :
    (natDenote output : ℚ) / ChartMoments.normDenominator =
      width ⟨element.val,inside⟩ * TensorMoments.diagonalSquare (tensorRational input) := by
  rw [square_successful ctx input element inside output next actual]
  calc
    _ = ((ChartMoments.widthWord ⟨element.val,inside⟩ : ℚ) / 2^32) *
        (ChartMoments.nativeSquare (tensorRational input) / ChartMoments.spatialNorm) := by
      unfold ChartMoments.normDenominator
      ring
    _ = _ := by rw [ChartMoments.width_word,ChartMoments.native_square_normalized]

end Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentResults
