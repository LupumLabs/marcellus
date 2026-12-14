import Mhd.Kyp.Hall.Locality.EnvelopeJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rational polynomials for conversion to the physical angle

Put `z = x / √21`. In this variable both the truncated sinc series and
the numerator of the physical rate have rational coefficients. The
squared prediction and the normalized budget agree through degree nine.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle
noncomputable section

open Real

def sinc (z : ℝ) := 1-7*z^2/2+147*z^4/40-147*z^6/80+343*z^8/640

def numerator (z : ℝ) :=
  1+35*z^2/8+29931*z^4/640+675*z^5/32-78541*z^6/1024-11475*z^7/32+
    1246192899*z^8/819200+4727565*z^9/1024

variable {z : ℝ}

private theorem mono (hz : 0 < z) (hu : z ≤ 1/8) (n : ℕ) :
    z^(n+1) ≤ z^n/8 := by
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hz.le n)]

theorem sinc_bounds (hz : 0 < z) (hu : z ≤ 1/8) :
    0 ≤ sinc z ∧ sinc z ≤ 1 := by
  have h := mono hz hu
  unfold sinc
  constructor <;> linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,pow_pos hz 8]

theorem numerator_bounds (hz : 0 < z) (hu : z ≤ 1/8) :
    1 ≤ numerator z ∧ numerator z ≤ 2 := by
  have h := mono hz hu
  unfold numerator
  constructor <;> linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,pow_pos hz 9]

set_option maxHeartbeats 2400000 in
theorem polynomial_bound (hz : 0 < z) (hu : z ≤ 1/8) :
    |jet (z*sinc z) - (numerator z)^2*(sinc z)^4| ≤ 25000*z^10 := by
  have h := mono hz hu
  unfold jet numerator sinc
  apply abs_le.mpr
  constructor <;> linarith only [
    h 10,h 11,h 12,h 13,h 14,h 15,h 16,h 17,h 18,h 19,
    h 20,h 21,h 22,h 23,h 24,h 25,h 26,h 27,h 28,h 29,
    h 30,h 31,h 32,h 33,h 34,h 35,h 36,h 37,h 38,h 39,
    h 40,h 41,h 42,h 43,h 44,h 45,h 46,h 47,h 48,h 49,
    h 50,h 51,h 52,h 53,h 54,h 55,h 56,h 57,h 58,h 59,
    h 60,h 61,h 62,h 63,h 64,h 65,h 66,h 67,h 68,h 69,
    h 70,h 71,h 72,h 73,h 74,h 75,h 76,h 77,h 78,h 79,h 80,pow_pos hz 81]

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle
