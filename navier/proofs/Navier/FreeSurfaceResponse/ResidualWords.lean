import Navier.FreeSurfaceResponse.ResidualPolynomial
import Navier.FreeSurfaceResponse.WordValues

/-! Rational original-word authority for the integer residual producer. The
nonfinite default is not admission. The parameter bridge preserves the exact
six original dyadics and the existing physical-scale adapter. -/

namespace Navier.FreeSurfaceResponse.ResidualWords

open Navier.Semantics BinaryEncoding ResidualPolynomial

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def rationalWord (word : ℕ) : ℚ :=
  match decode .binary64 (word % 2^63) with
  | none => 0
  | some units => if word/2^63 = 0 then (units : ℚ)/2^1074 else -(units : ℚ)/2^1074

theorem rationalWord_cast (word : ℕ) : (rationalWord word : ℝ) = wordValue word := by
  unfold rationalWord wordValue
  cases decoded : decode .binary64 (word % 2^63) with
  | none => simp
  | some units =>
    split_ifs <;> push_cast <;> rfl

theorem rationalWord_positive (word : ℕ) (admitted : PositiveWord word) :
    0 < rationalWord word := by
  have positive := wordValue_positive word admitted
  rw [← rationalWord_cast] at positive
  exact_mod_cast positive

def rationalParameters (words : ParameterWords) : RationalParameters where
  depth := rationalWord (words.bits 0)
  density := rationalWord (words.bits 1)
  viscosity := rationalWord (words.bits 2)
  gravity := rationalWord (words.bits 3)
  surfaceTension := rationalWord (words.bits 4)
  fundamental := rationalWord (words.bits 5)
  depth_pos := rationalWord_positive _ (words.admitted 0)
  density_pos := rationalWord_positive _ (words.admitted 1)
  viscosity_pos := rationalWord_positive _ (words.admitted 2)
  gravity_pos := rationalWord_positive _ (words.admitted 3)
  surfaceTension_pos := rationalWord_positive _ (words.admitted 4)
  fundamental_pos := rationalWord_positive _ (words.admitted 5)

/-- Rational assembly and the accepted original-word physical model use
literally the same physical parameter point. -/
theorem rationalParameters_original (words : ParameterWords) :
    (rationalParameters words).parameters = words.parameters := by
  simp only [rationalParameters, RationalParameters.parameters, ParameterWords.parameters,
    rationalWord_cast]

theorem common_scale_physical (word : ℕ) (numerator : ℤ) (scale : ℕ)
    (exact : rationalWord word = (numerator : ℚ)/scale) :
    wordValue word = (numerator : ℝ)/scale := by
  rw [← rationalWord_cast, exact]
  push_cast
  rfl

end
end Navier.FreeSurfaceResponse.ResidualWords
