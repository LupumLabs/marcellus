import Navier.ObservationCertificates.ResidualOrbitRotation
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace Navier.ObservationCertificates.ResidualTangency

open ResidualOrbitRotation

/-- Gaussian numerator of the rational unit rotation with denominator five. -/
def rotationNumerator : GaussianInt := ⟨3, 4⟩

theorem rationalRotation_eq_complex : (rationalRotation : ℂ) = (3 + 4 * Complex.I) / 5 := by
  apply Complex.ext <;> norm_num [rationalRotation, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

theorem rationalRotation_re_pow (n : ℕ) :
    ((rationalRotation ^ n : Circle) : ℂ).re = (↑(rotationNumerator ^ n).re : ℝ) / 5 ^ n := by
  have rotation : (rationalRotation : ℂ) = (rotationNumerator : ℂ) / ((5 : ℝ) : ℂ) := by
    rw [rationalRotation_eq_complex]
    congr 1
  rw [Circle.coe_pow, rotation, div_pow, ← map_pow, ← Complex.ofReal_pow,
    Complex.div_ofReal_re, GaussianInt.intCast_re]

end Navier.ObservationCertificates.ResidualTangency
