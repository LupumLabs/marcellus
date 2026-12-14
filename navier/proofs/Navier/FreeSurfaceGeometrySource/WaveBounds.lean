import Navier.FreeSurfaceGeometrySource.Meaning

/-! Bounds for the exact correlated three-mode graph. No random-phase,
independence or continuous-spectrum assumption is used. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.WaveBounds

open free_surface.geometry Arithmetic

theorem cauchy_two (a b c d : ℝ) :
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
  nlinarith [sq_nonneg (a*d-b*c)]

theorem quadrature_bound (a b angle : ℝ) :
    |a*(Real.sqrt 2*Real.cos angle)+b*(Real.sqrt 2*Real.sin angle)| ≤
      Real.sqrt (2*(a^2+b^2)) := by
  have unscaled := cauchy_two a b (Real.cos angle) (Real.sin angle)
  have circle : (Real.cos angle)^2+(Real.sin angle)^2 = 1 :=
    Real.cos_sq_add_sin_sq angle
  rw [circle, mul_one] at unscaled
  have rootTwo : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have rootSquare := Real.sq_sqrt (by positivity : 0 ≤ 2*(a^2+b^2))
  have rootNonnegative := Real.sqrt_nonneg (2*(a^2+b^2))
  have expression : a*(Real.sqrt 2*Real.cos angle)+b*(Real.sqrt 2*Real.sin angle) =
      Real.sqrt 2*(a*Real.cos angle+b*Real.sin angle) := by ring
  rw [expression, abs_mul]
  have squared : (|Real.sqrt (2 : ℝ)| * |a*Real.cos angle+b*Real.sin angle|)^2 ≤
      (Real.sqrt (2*(a^2+b^2)))^2 := by
    rw [mul_pow, sq_abs, sq_abs, rootTwo, rootSquare]
    nlinarith
  exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) rootNonnegative).mp squared

theorem mode_height_bound (graph : Graph) (mode : Fin 3) (x y : ℝ) :
    |Meaning.modeHeight graph mode x y| ≤ Meaning.amplitude graph mode := by
  exact quadrature_bound _ _ _

theorem angular_derivative_bound (graph : Graph) (mode : Fin 3) (x y : ℝ) :
    |Meaning.coefficient graph mode 1*(Real.sqrt 2*Real.cos (Meaning.angle graph mode x y))-
        Meaning.coefficient graph mode 0*(Real.sqrt 2*Real.sin (Meaning.angle graph mode x y))| ≤
      Meaning.amplitude graph mode := by
  have included := quadrature_bound (Meaning.coefficient graph mode 1)
    (-Meaning.coefficient graph mode 0) (Meaning.angle graph mode x y)
  simpa only [Meaning.amplitude, sub_eq_add_neg, neg_mul, neg_sq, add_comm] using included

#print axioms quadrature_bound
#print axioms mode_height_bound
#print axioms angular_derivative_bound

end Navier.FreeSurfaceGeometrySource.WaveBounds
