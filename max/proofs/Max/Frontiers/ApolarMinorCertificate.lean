import Max.Frontiers.ApolarDivisibility
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A verified full minor excludes the divisibility kernel on the entire length half-line. -/

namespace Max.ApolarMinorCertificate

open Matrix MvPolynomial Max.ApolarDivisibility
open scoped BigOperators Matrix

set_option autoImplicit false

noncomputable section

def evaluate {degree : ℕ} (c : Fin (degree + 1) → ℚ) (τ : ℝ) : ℝ :=
  ∑ j, (c j : ℝ) * τ ^ j.val

theorem evaluate_pos {degree : ℕ} (c : Fin (degree + 1) → ℚ)
    (constant : 0 < c 0) (nonnegative : ∀ j, 0 ≤ c j) {τ : ℝ} (length : 0 ≤ τ) :
    0 < evaluate c τ := by
  unfold evaluate
  rw [Fin.sum_univ_succ]
  apply add_pos_of_pos_of_nonneg
  · simpa using (show 0 < (c 0 : ℝ) by exact_mod_cast constant)
  · exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (by exact_mod_cast nonnegative j.succ) (pow_nonneg length _))

/-- The determinant identity binds the sign check to specific distinct rows
of the assembled matrix. The scalar absorbs row scaling and orientation. -/
structure SignMinor {Rows : Type*} {n : ℕ} (family : ℝ → Matrix Rows (Fin n) ℝ)
    (degree : ℕ) where
  rows : Fin n ↪ Rows
  coefficient : Fin (degree + 1) → ℚ
  constant : 0 < coefficient 0
  nonnegative : ∀ j, 0 ≤ coefficient j
  scale : ℚ
  scale_ne_zero : scale ≠ 0
  determinant : ∀ τ, ((family τ).submatrix rows id).det = (scale : ℝ) * evaluate coefficient τ

theorem SignMinor.det_ne_zero {Rows : Type*} {n degree : ℕ} {family : ℝ → Matrix Rows (Fin n) ℝ}
    (minor : SignMinor family degree) {τ : ℝ} (length : 0 ≤ τ) :
    ((family τ).submatrix minor.rows id).det ≠ 0 := by
  rw [minor.determinant]
  exact mul_ne_zero (by exact_mod_cast minor.scale_ne_zero)
    (evaluate_pos minor.coefficient minor.constant minor.nonnegative length).ne'

/-- The full rectangular coefficient equations admit only the zero pair at
every nonnegative length parameter. -/
theorem SignMinor.zero_kernel {Rows : Type*} {n degree : ℕ} {family : ℝ → Matrix Rows (Fin n) ℝ}
    (minor : SignMinor family degree) {τ : ℝ} (length : 0 ≤ τ)
    {v : Fin n → ℝ} (zero : family τ *ᵥ v = 0) : v = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (minor.det_ne_zero length)
  funext i
  simpa only [Matrix.mulVec, Matrix.submatrix_apply, id_eq, Pi.zero_apply] using
    congrFun zero (minor.rows i)

abbrev QuarticMonomial (ι : Type*) := {m : ι →₀ ℕ // m.degree = 4}

abbrev ScreenDomain (ι : Type*) := symmetricMatrices ι ℝ × homogeneousSubmodule ι ℝ 2

/-- A column consists of the actual ordinary quartic coefficients of the screen
applied to one basis direction. The basis fixes the column ordering. -/
def coefficientMatrix {ι : Type*} [Fintype ι] {n : ℕ} (basis : Module.Basis (Fin n) ℝ (ScreenDomain ι))
    (E Phi : MvPolynomial ι ℝ) : Matrix (QuarticMonomial ι) (Fin n) ℝ :=
  LinearMap.toMatrix' ((LinearMap.pi fun m : QuarticMonomial ι =>
    (lcoeff ℝ m.val).comp (divisibilityScreen E Phi)).comp basis.equivFun.symm.toLinearMap)

theorem coefficientMatrix_apply {ι : Type*} [Fintype ι] {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (ScreenDomain ι)) (E Phi : MvPolynomial ι ℝ)
    (row : QuarticMonomial ι) (column : Fin n) :
    coefficientMatrix basis E Phi row column =
      (divisibilityScreen E Phi (basis column)).coeff row.val := by
  rw [coefficientMatrix, LinearMap.toMatrix'_apply]
  change (divisibilityScreen E Phi (basis.equivFun.symm (Pi.single column 1))).coeff row.val = _
  rw [Basis.equivFun_symm_single]

/-- A signed minor of the assembled matrix certifies exclusion at every target
and every nonnegative length parameter. -/
theorem excludes_cancellation_of_signMinor {ι : Type*} [Fintype ι] {n degree : ℕ}
    (basis : Module.Basis (Fin n) ℝ (ScreenDomain ι))
    (E : ℝ → MvPolynomial ι ℝ) (Phi : MvPolynomial ι ℝ)
    (minor : SignMinor (fun τ => coefficientMatrix basis (E τ) Phi) degree)
    {τ : ℝ} (length : 0 ≤ τ) (quadratic : (E τ).IsHomogeneous 2)
    {B : Matrix ι ι ℝ} (symmetric : B.IsSymm) {K : ℝ}
    (cancels : quadApply B (K • E τ ^ 3 - Phi) = 0) : B = 0 := by
  refine excludes_cancellation_of_screen_injective (E τ) Phi quadratic ?_ symmetric cancels
  intro x y equal
  have vanish : divisibilityScreen (E τ) Phi (x - y) = 0 := by rw [map_sub, equal, sub_self]
  have product : coefficientMatrix basis (E τ) Phi *ᵥ basis.equivFun (x - y) = 0 := by
    rw [coefficientMatrix, LinearMap.toMatrix'_mulVec]
    ext m
    change (divisibilityScreen (E τ) Phi (basis.equivFun.symm (basis.equivFun (x - y)))).coeff
      m.val = 0
    rw [LinearEquiv.symm_apply_apply, vanish, coeff_zero]
  have difference : x - y = 0 := by
    apply basis.equivFun.injective
    simpa only [map_zero] using minor.zero_kernel length product
  exact sub_eq_zero.mp difference

/-- A determinant can stay positive despite a negative coefficient. -/
theorem mixed_sign_positive (τ : ℝ) : 0 < τ ^ 2 - τ + 1 := by
  nlinarith [sq_nonneg (τ - 1 / 2)]

/-- A unit-length determinant can vanish at a different positive length. -/
theorem unit_length_insufficient : (1 : ℚ) - 2 ≠ 0 ∧ (2 : ℚ) - 2 = 0 := by
  norm_num

end
end Max.ApolarMinorCertificate
