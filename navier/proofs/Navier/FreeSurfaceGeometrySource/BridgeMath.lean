import Navier.FreeSurfaceGeometrySource.Division
import Navier.FreeSurfaceGeometrySource.PhaseIdentity

/-! Real-pi interpretation of the exact integer quotient bounds. This module
contains no conversion oracle; source calls discharge the integer premises. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.BridgeMath

open free_surface.geometry Arithmetic

def period : ℤ := 18446744073709551616
def tauLower : ℤ := 1768559438007110
def tauUpper : ℤ := 1768559438007112

theorem tau_bounds : (tauLower : ℝ) < (2*Real.pi)*scale ∧
    (2*Real.pi)*scale < (tauUpper : ℝ) := by
  have bounds := Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds
  norm_num [Navier.Semantics.FreeSurfacePhaseTaylor.scale, tauLower, tauUpper, scale] at bounds ⊢
  constructor <;> linarith [bounds.1, bounds.2]

structure QuotientBounds (radians : Interval) (lower upper : I128) : Prop where
  lower0 : lower.val*tauLower ≤ radians.lower.val*period
  lower1 : lower.val*tauUpper ≤ radians.lower.val*period
  upper0 : radians.upper.val*period ≤ upper.val*tauLower
  upper1 : radians.upper.val*period ≤ upper.val*tauUpper

theorem turns_between {radians : Interval} {lower upper : I128} {angle : ℝ}
    (inside : Contains radians angle) (bounds : QuotientBounds radians lower upper) :
    (lower.val : ℝ) ≤ angle*(period : ℝ)/(2*Real.pi) ∧
      angle*(period : ℝ)/(2*Real.pi) ≤ upper.val := by
  have periodPositive : (0 : ℝ) < period := by norm_num [period]
  have enclosed := Division.ratio_between
    (a := (radians.lower.val : ℝ)*(period : ℝ))
    (b := (radians.upper.val : ℝ)*(period : ℝ))
    (c := (tauLower : ℝ)) (d := (tauUpper : ℝ))
    (x := angle*scale*(period : ℝ)) (y := (2*Real.pi)*scale)
    (lower := (lower.val : ℝ)) (upper := (upper.val : ℝ))
    (mul_le_mul_of_nonneg_right inside.1 periodPositive.le)
    (mul_le_mul_of_nonneg_right inside.2 periodPositive.le)
    tau_bounds.1.le tau_bounds.2.le (by norm_num [tauLower])
    (by exact_mod_cast bounds.lower0) (by exact_mod_cast bounds.lower1)
    (by exact_mod_cast bounds.upper0) (by exact_mod_cast bounds.upper1)
  have same : angle*scale*(period : ℝ)/((2*Real.pi)*scale) =
      angle*(period : ℝ)/(2*Real.pi) := by
    field_simp [ne_of_gt scale_pos, ne_of_gt Real.pi_pos]
  simpa only [same] using enclosed

theorem distance_from_lower {angle lower upper error radius : ℝ}
    (first : lower ≤ angle*18446744073709551616/(2*Real.pi))
    (last : angle*18446744073709551616/(2*Real.pi) ≤ upper)
    (rounded : upper-lower ≤ error*65536)
    (stored : error*1768559438007112/281474976710656 ≤ radius) :
    0 ≤ radius ∧
      |angle-lower/18446744073709551616*(2*Real.pi)| * 281474976710656 ≤ radius := by
  have piPositive : 0 < 2*Real.pi := by positivity
  have widthNonnegative : 0 ≤ upper-lower := sub_nonneg.mpr (first.trans last)
  have errorNonnegative : 0 ≤ error := by nlinarith
  have tauUpperBound := tau_bounds.2.le
  norm_num [tauUpper, scale] at tauUpperBound
  have firstScaled := (le_div_iff₀ piPositive).mp first
  have lastScaled := (div_le_iff₀ piPositive).mp last
  have differenceNonnegative : 0 ≤ angle-lower/18446744073709551616*(2*Real.pi) := by
    nlinarith
  have widthBound : (upper-lower)*(2*Real.pi) ≤ error*65536*(2*Real.pi) :=
    mul_le_mul_of_nonneg_right rounded piPositive.le
  have tauBound : error*65536*(2*Real.pi)*281474976710656 ≤ error*65536*1768559438007112 := by
    have multiplier : 0 ≤ error*65536 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left tauUpperBound multiplier]
  constructor
  · nlinarith
  · rw [abs_of_nonneg differenceNonnegative]
    nlinarith

#print axioms tau_bounds
#print axioms turns_between
#print axioms distance_from_lower

end Navier.FreeSurfaceGeometrySource.BridgeMath
