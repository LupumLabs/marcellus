import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.Quotients
import Navier.FreeSurfaceResponse.ResidualWords

/-! Successful source decoding identifies the exact original dyadic. Magnitude
is interpreted only after the signed value has been identified.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.WordMeaning

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)
open free_surface.response.residual

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def scale (bits : U32) : ℝ := (2 : ℝ) ^ bits.val

theorem scale_positive (bits : U32) : 0 < scale bits := by
  exact pow_pos (by norm_num) _

theorem small_finite (word : U64) (bits : U32) (bound : bits.val < 256)
    (output : arithmetic.Integer 4#usize)
    (actual : scaled_small word bits = ok (.Ok output)) :
    Navier.SourceProofs.Word.exponent word < 2047 := by
  rw [SharedArithmetic.scaled_small_call] at actual
  exact (WordAdmission.scaled_small_successful word bits bound output actual).1

theorem small_real (word : U64) (bits : U32) (bound : bits.val < 256)
    (output : arithmetic.Integer 4#usize)
    (actual : scaled_small word bits = ok (.Ok output)) :
    (SignedArithmetic.denote output : ℝ) / scale bits = wordValue word.val := by
  rw [SharedArithmetic.scaled_small_call] at actual
  have equation := (WordAdmission.scaled_small_successful word bits bound output actual).2.1
  have casted : (SignedArithmetic.denote output : ℝ) / (2 : ℝ) ^ bits.val =
      (ResidualWords.rationalWord word.val : ℝ) := by exact_mod_cast equation
  simpa only [scale, ResidualWords.rationalWord_cast] using casted

theorem small_real_mul (word : U64) (bits : U32) (bound : bits.val < 256)
    (output : arithmetic.Integer 4#usize)
    (actual : scaled_small word bits = ok (.Ok output)) :
    (SignedArithmetic.denote output : ℝ) = scale bits * wordValue word.val := by
  have equation := (div_eq_iff (scale_positive bits).ne').mp (small_real word bits bound output actual)
  simpa only [mul_comm] using equation

theorem small_magnitude (word : U64) (bits : U32) (bound : bits.val < 256)
    (output : arithmetic.Integer 4#usize)
    (actual : scaled_small word bits = ok (.Ok output)) :
    (denote output.magnitude : ℝ) = scale bits * |wordValue word.val| := by
  have magnitude := Navier.FreeSurfaceResponseSurfaceNormalSource.Quotients.magnitude output
  rw [small_real_mul word bits bound output actual, abs_mul,
    abs_of_pos (scale_positive bits)] at magnitude
  exact magnitude.symm

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.WordMeaning
