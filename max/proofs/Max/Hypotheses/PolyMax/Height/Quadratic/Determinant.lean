import Max.Hypotheses.PolyMax.Height.Dependence.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Weight and specialization of a polynomial determinant -/

namespace Max.Hypotheses.PolyMax.Height.Quadratic

open MvPolynomial Finset Matrix

set_option autoImplicit false
noncomputable section

variable {σ ι : Type} [Fintype ι] [DecidableEq ι] {R b : ℕ}

theorem weight_det {A : Matrix ι ι (Poly σ)} (size : Fintype.card ι ≤ R)
    (entry : ∀ i j, weight (A i j) ≤ 2^(b+2)) :
    weight A.det ≤ 2^((b+3)*R^2) := by
  let n := Fintype.card ι
  rw [Matrix.det_apply]
  have small (p : Equiv.Perm ι) :
      weight (Equiv.Perm.sign p • ∏ i, A (p i) i) ≤ (2^(b+2))^n := by
    have h : weight (∏ i, A (p i) i) ≤ (2^(b+2))^n := (weight_prod_le ..).trans
      (by simpa [n] using prod_le_prod' (s := univ) (fun i _ => entry (p i) i))
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e|e <;> simpa [e] using h
  refine (weight_sum_le ..).trans ((sum_le_sum fun p _ => small p).trans ?_)
  rw [sum_const,card_univ,Fintype.card_perm,smul_eq_mul]
  have fac : n.factorial ≤ (2^R)^n := (Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left (size.trans Nat.lt_two_pow_self.le) _)
  refine (Nat.mul_le_mul_right _ fac).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have sq : n ≤ R^2 := size.trans (Nat.le_self_pow (by decide) _)
  have mul : R*n ≤ R^2 := by rw [pow_two]; exact Nat.mul_le_mul_left R size
  linarith [Nat.mul_le_mul_left (b+2) sq]

theorem value_det (A : Matrix ι ι (Poly σ)) (z : σ → ℝ) :
    value A.det z = (Matrix.of fun i j => value (A i j) z).det := by
  exact (eval₂Hom (Int.castRingHom ℝ) z).map_det A

end
end Max.Hypotheses.PolyMax.Height.Quadratic
