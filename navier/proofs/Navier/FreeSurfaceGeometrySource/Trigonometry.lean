import Navier.FreeSurfaceGeometrySource.Bridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Error transport for the normalized Fourier quadratures. Wrapped coordinate
errors are combined with the actual integer modes before the source expansion. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Trigonometry

open Arithmetic

theorem sqrt_two_nonnegative : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _

theorem sqrt_two_le_two : Real.sqrt (2 : ℝ) ≤ 2 := by
  have square : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [sqrt_two_nonnegative]

theorem normalized_cos_lipschitz (first second : ℝ) :
    |Real.sqrt 2*Real.cos first-Real.sqrt 2*Real.cos second| ≤ 2*|first-second| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg sqrt_two_nonnegative]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le first second)
    sqrt_two_nonnegative).trans (mul_le_mul_of_nonneg_right sqrt_two_le_two (abs_nonneg _))

theorem normalized_sin_lipschitz (first second : ℝ) :
    |Real.sqrt 2*Real.sin first-Real.sqrt 2*Real.sin second| ≤ 2*|first-second| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg sqrt_two_nonnegative]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le first second)
    sqrt_two_nonnegative).trans (mul_le_mul_of_nonneg_right sqrt_two_le_two (abs_nonneg _))

theorem combined_distance {a b x y first second errorFirst errorSecond : ℝ}
    (firstMode : 0 ≤ first) (secondMode : 0 ≤ second)
    (firstDistance : |a-x| * scale ≤ errorFirst)
    (secondDistance : |b-y| * scale ≤ errorSecond) :
    |(first*a+second*b)-(first*x+second*y)| * scale ≤
      first*errorFirst+second*errorSecond := by
  have same : (first*a+second*b)-(first*x+second*y) = first*(a-x)+second*(b-y) := by ring
  rw [same]
  have triangle := abs_add_le (first*(a-x)) (second*(b-y))
  rw [abs_mul, abs_mul, abs_of_nonneg firstMode, abs_of_nonneg secondMode] at triangle
  have scaled := mul_le_mul_of_nonneg_right triangle scale_pos.le
  have firstBound := mul_le_mul_of_nonneg_left firstDistance firstMode
  have secondBound := mul_le_mul_of_nonneg_left secondDistance secondMode
  nlinarith

theorem quadrature_distance {a b x y first second errorFirst errorSecond : ℝ}
    (firstMode : 0 ≤ first) (secondMode : 0 ≤ second)
    (firstDistance : |a-x| * scale ≤ errorFirst)
    (secondDistance : |b-y| * scale ≤ errorSecond) :
    |Real.sqrt 2*Real.cos (first*a+second*b)-
      Real.sqrt 2*Real.cos (first*x+second*y)| * scale ≤
        2*(first*errorFirst+second*errorSecond) ∧
    |Real.sqrt 2*Real.sin (first*a+second*b)-
      Real.sqrt 2*Real.sin (first*x+second*y)| * scale ≤
        2*(first*errorFirst+second*errorSecond) := by
  have distance := combined_distance firstMode secondMode firstDistance secondDistance
  have cosine := mul_le_mul_of_nonneg_right
    (normalized_cos_lipschitz (first*a+second*b) (first*x+second*y)) scale_pos.le
  have sine := mul_le_mul_of_nonneg_right
    (normalized_sin_lipschitz (first*a+second*b) (first*x+second*y)) scale_pos.le
  constructor <;> nlinarith

theorem integer_lift (first second n m : ℤ) (x y : ℝ) :
    Real.cos ((first : ℝ)*(x+n*(2*Real.pi))+(second : ℝ)*(y+m*(2*Real.pi))) =
      Real.cos ((first : ℝ)*x+(second : ℝ)*y) ∧
    Real.sin ((first : ℝ)*(x+n*(2*Real.pi))+(second : ℝ)*(y+m*(2*Real.pi))) =
      Real.sin ((first : ℝ)*x+(second : ℝ)*y) := by
  have same : (first : ℝ)*(x+n*(2*Real.pi))+(second : ℝ)*(y+m*(2*Real.pi)) =
      ((first : ℝ)*x+(second : ℝ)*y) + ((first*n+second*m : ℤ) : ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [same, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

#print axioms normalized_cos_lipschitz
#print axioms quadrature_distance
#print axioms integer_lift

end Navier.FreeSurfaceGeometrySource.Trigonometry
