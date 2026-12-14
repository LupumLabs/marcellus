import Navier.FreeSurface.PiecewisePolynomialIntegral

/-! Kernel-checked exact controls, including signed terms and unequal widths. -/

namespace Navier.FreeSurface.PiecewisePolynomialRegressions

open Polynomial
open Navier.FreeSurface.PiecewisePolynomial
open Navier.Semantics.FreeSurfacePolynomial
open Navier.Semantics.FreeSurfacePolynomialDenotation

set_option autoImplicit false

noncomputable section

theorem bubble_area : moment (localPolynomial 0 0 (fun _ : Fin 1 => 6)) = 1 := by
  rw [local_moment]
  norm_num [Fin.sum_univ_succ]

theorem signed_local_expansion :
    localPolynomial 2 (-1) (fun _ : Fin 1 => 3) = dense ![2, 0, -3] := by
  norm_num [localPolynomial, dense, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial]
  simp only [C_ofNat]
  ring

theorem unequal_width_moment :
    (1 / 8 : ℚ) * moment (dense ![2, 0, -3]) = 1 / 8 := by
  rw [dense_moment]
  norm_num [Fin.sum_univ_succ]

theorem signed_square_moment :
    (1 / 8 : ℚ) * moment (dense ![2, 0, -3] * dense ![2, 0, -3]) = 9 / 40 := by
  rw [dense_product_moment]
  norm_num [Fin.sum_univ_succ]

theorem different_degree_cross_moment :
    (1 / 8 : ℚ) * moment (dense ![1, 1] * dense ![1, -1, 2]) = 11 / 48 := by
  rw [dense_product_moment]
  norm_num [Fin.sum_univ_succ]

theorem weighted_moment : moment (dense ![2, 0, -3] * X ^ 2) = 1 / 15 := by
  rw [dense_weighted_moment]
  norm_num [Fin.sum_univ_succ]

theorem primitive_square_moment :
    (1 / 8 : ℚ) * moment (dense ![0, 1 / 4, 0, -1 / 8] ^ 2) = 71 / 53760 := by
  rw [pow_two, dense_product_moment]
  norm_num [Fin.sum_univ_succ]

theorem cumulative_unequal_width_join :
    (primitive (1 / 8) 0 (dense ![2, 0, -3])).eval 1 =
      (primitive (7 / 8) (1 / 8) (dense ![-1, 4])).eval 0 := by
  rw [primitive_right, primitive_left, dense_moment]
  norm_num [Fin.sum_univ_succ]

theorem independent_constant_breaks_join :
    (primitive (1 / 8) 0 (dense ![2, 0, -3])).eval 1 ≠
      (primitive (7 / 8) 0 (dense ![-1, 4])).eval 0 := by
  rw [primitive_right, primitive_left, dense_moment]
  norm_num [Fin.sum_univ_succ]

theorem one_element_old_quadratic :
    primitive 1 0 (localPolynomial 0 2 (fun _ : Fin 1 => 0)) = X ^ 2 := by
  have input : localPolynomial 0 2 (fun _ : Fin 1 => 0) = monomial 1 2 := by
    norm_num [localPolynomial, dense, Fin.sum_univ_succ, ← C_mul_X_eq_monomial]
  rw [input]
  rw [primitive, forwardRat_monomial]
  norm_num [← C_mul_X_pow_eq_monomial]

theorem one_element_old_trace_free_cubic :
    primitive 1 0 (localPolynomial 0 1 (fun _ : Fin 1 => -3)) = X ^ 3 - X ^ 2 := by
  have input : localPolynomial 0 1 (fun _ : Fin 1 => -3) =
      monomial 2 3 - monomial 1 2 := by
    norm_num [localPolynomial, dense, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial]
    simp only [C_ofNat]
    ring
  rw [input]
  rw [primitive, forwardRat_sub, forwardRat_monomial, forwardRat_monomial]
  norm_num [← C_mul_X_pow_eq_monomial]

theorem original_width_controls_jet :
    jet 1 (1 / 4) (1 / 8) (dense ![2, 0, -3]) (5 / 16) = -24 := by
  norm_num [jet, PiecewisePolynomial.value, chart, PiecewisePolynomial.realPolynomial,
    dense, Fin.sum_univ_succ,
    derivative_monomial]

theorem signed_unequal_width_C1 :
    ContDiff ℝ 1 (glue (1 / 8)
      (value 0 (1 / 8) (primitive (1 / 8) 0 (dense ![2, 0, -3])))
      (value (1 / 8) (7 / 8) (primitive (7 / 8) (1 / 8) (dense ![-1, 4])))) := by
  have joined : (dense ![2, 0, -3]).eval 1 = (dense ![-1, 4]).eval 0 := by
    norm_num [dense, Fin.sum_univ_succ]
  have h := primitive_join_contDiff 0 (1 / 8) (7 / 8) 0
    (dense ![2, 0, -3]) (dense ![-1, 4]) (by norm_num) (by norm_num) joined
  have area : moment (dense ![2, 0, -3]) = 1 := by
    rw [dense_moment]
    norm_num [Fin.sum_univ_succ]
  simpa [area] using h

end
end Navier.FreeSurface.PiecewisePolynomialRegressions
