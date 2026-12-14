import Navier.FreeSurfaceResponse.Enrichment

/-! Complete finite spatial support and clamping of the original basis sums.
The transverse velocity is the derivative of its clamped potential. -/

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalBasis

open Polynomial Navier.FreeSurfaceResponse
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def clampedSum (family : Fin 8 → ClampedPolynomial) (a : Fin 8 → ℚ) : ClampedPolynomial where
  polynomial := ∑ index, a index • (family index).polynomial
  bottom := by simp [Polynomial.eval_finsetSum, (family _).bottom]
  bottom_slope := by simp [Polynomial.eval_finsetSum, (family _).bottom_slope]

def w (a : Fin 8 → ℚ) : ClampedPolynomial := clampedSum poloidal a
def zeta (a : Fin 8 → ℚ) : ClampedPolynomial := clampedSum transversePotential a

private theorem double_support (a : Fin 8 → ℚ) (depth : Nat) (outside : 10 ≤ depth) :
    (doublePrimitive a).coeff depth = 0 := by
  simp only [doublePrimitive, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro index _
  rw [if_neg (by have := index.isLt; omega)]

theorem poloidal_support (index : Fin 8) (depth : Nat) (outside : 10 ≤ depth) :
    (poloidal index).polynomial.coeff depth = 0 := by
  unfold poloidal
  split_ifs
  · simp [beta0, Polynomial.coeff_X_pow, show depth ≠ 2 by omega]
  · simp [beta1, Polynomial.coeff_X_pow, show depth ≠ 2 by omega, show depth ≠ 3 by omega]
  · exact double_support _ depth outside

theorem zeta_support (index : Fin 8) (depth : Nat) (outside : 10 ≤ depth) :
    (transversePotential index).polynomial.coeff depth = 0 := by
  unfold transversePotential
  split_ifs
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show depth ≠ 2 by omega]
  · exact double_support _ depth outside

theorem w_support (a : Fin 8 → ℚ) (depth : Nat) (outside : 10 ≤ depth) :
    (w a).polynomial.coeff depth = 0 := by
  simp only [w, clampedSum, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    poloidal_support _ depth outside, mul_zero, Finset.sum_const_zero]

theorem potential_support (a : Fin 8 → ℚ) (depth : Nat) (outside : 10 ≤ depth) :
    (zeta a).polynomial.coeff depth = 0 := by
  simp only [zeta, clampedSum, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    zeta_support _ depth outside, mul_zero, Finset.sum_const_zero]

theorem chi_support (a : Fin 8 → ℚ) (depth : Nat) (outside : 9 ≤ depth) :
    (zeta a).polynomial.derivative.coeff depth = 0 := by
  rw [Polynomial.coeff_derivative, potential_support a (depth+1) (by omega)]
  simp

theorem w_degree (a : Fin 8 → ℚ) : (w a).polynomial.natDegree ≤ 9 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro depth above
  exact w_support a depth (by omega)

theorem zeta_degree (a : Fin 8 → ℚ) : (zeta a).polynomial.natDegree ≤ 9 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro depth above
  exact potential_support a depth (by omega)

theorem chi_degree (a : Fin 8 → ℚ) : (zeta a).polynomial.derivative.natDegree ≤ 8 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro depth above
  exact chi_support a depth (by omega)

theorem w_coeff (a : Fin 8 → ℚ) (depth : Nat) :
    (w a).polynomial.coeff depth = ∑ index, a index * (poloidal index).polynomial.coeff depth := by
  simp only [w, clampedSum, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]

theorem chi_coeff (a : Fin 8 → ℚ) (depth : Nat) :
    (zeta a).polynomial.derivative.coeff depth =
      ∑ index, a index * (transversePotential index).polynomial.derivative.coeff depth := by
  simp only [zeta, clampedSum, Polynomial.derivative_sum, Polynomial.derivative_smul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalBasis
