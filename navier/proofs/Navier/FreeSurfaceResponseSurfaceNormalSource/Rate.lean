import Navier.FreeSurfaceResponseSurfaceNormalSource.Funs
import Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic
import Navier.FreeSurfaceResponseDetailBoundSource.Rate

/-! Honest contact with the unchanged original-duration endpoint-rate body.
The new emitted definition is compared to the previously proved emitted body;
the caller supplies an actual successful new call, never a rate equality.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Rate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem call (row : free_surface.response.words.RowWords) (index : Usize)
    (right : Bool) (bits : U32) :
    free_surface.response.surface_normal.kernel.rate_numerator row index right bits =
      NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.rate_numerator
        row index right bits := by
  simp only [free_surface.response.surface_normal.kernel.rate_numerator,
    NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.observation_bound.kernel.rate_numerator,
    free_surface.response.MAX_VERTICAL,
    NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.MAX_VERTICAL,
    SharedArithmetic.scaled_small_call, SharedArithmetic.signed_widen_call,
    SharedArithmetic.signed_subtract_call, SharedArithmetic.scale_word_call, SharedArithmetic.signed_add_call,
    Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic.scaled_small_call,
    Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic.signed_widen_call,
    Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic.signed_subtract_call,
    Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic.scale_word_call,
    Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic.signed_add_call]
  rfl

theorem successful (row : free_surface.response.words.RowWords) (index : Usize)
    (inside : index.val < 8) (right : Bool) (bits : U32) (bound : bits.val < 256)
    (output : free_surface.response.residual.arithmetic.Integer 64#usize)
    (actual : free_surface.response.surface_normal.kernel.rate_numerator row index right bits = ok (.Ok output)) :
    (Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.denote output : ℝ) =
      Navier.FreeSurfaceResponseDetailBoundSource.WordMeaning.scale bits *
        Navier.FreeSurfaceResponseDetail.ExactComponents.rateNumerator row .poloidal ⟨index.val, inside⟩ right := by
  rw [call] at actual
  exact Navier.FreeSurfaceResponseDetailBoundSource.Rate.successful row index inside right bits bound output actual

end Navier.FreeSurfaceResponseSurfaceNormalSource.Rate
