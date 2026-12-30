import Max.Hypotheses.PolyMax.Curve.Rational
import Max.Hypotheses.PolyMax.Discriminant.Expansion
import Max.Hypotheses.PolyMax.Index.Signed.Correction
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # The spatial Jacobian along a rational path

With chart denominator b, each row is divided by |b|³. Each summand
then has a degree-2d numerator times an inverse fifth power of the
cleared distance. The positive determinant factor is |b|⁻⁹.
-/

namespace Max.Hypotheses.PolyMax.Discriminant

open Electrostatics Polynomial Curve Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Coordinates} {b : ℝ[X]} {t : ℝ}

def block (p : Fin n → Space) (q : Fin n → ℝ) (a : Coordinates) (b : ℝ[X]) (k : Fin n) :
    Matrix (Fin 3) (Fin 3) ℝ[X] :=
  Matrix.of fun i j => C (q k) * (square a b p k * C (if i = j then 1 else 0) -
    C 3 * (offset a b p k j * offset a b p k i))

theorem block_degree (p : Fin n → Space) (q : Fin n → ℝ)
    (ha : ∀ i, (a i).natDegree ≤ d) (hb : b.natDegree ≤ d) (k : Fin n) (i j : Fin 3) :
    (block p q a b k i j).natDegree ≤ 2*d := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
  · exact (natDegree_mul_C_le _ _).trans (square_degree ha hb p k)
  · rw [two_mul]
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
      (Nat.add_le_add (offset_degree ha hb p k _) (offset_degree ha hb p k _)))

private def matrix (L : Space →L[ℝ] Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ⟪L (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫

private theorem det_matrix (L : Space →L[ℝ] Space) : (matrix L).det = L.det := by
  let u := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have eq : matrix L = LinearMap.toMatrix u u L.toLinearMap := by
    ext i j
    simp [matrix, u, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]
  rw [eq, LinearMap.det_toMatrix]

private theorem entry (ht : b.eval t ≠ 0) (off : ∀ k, rational a b t ≠ p k)
    (q : Fin n → ℝ) (i j : Fin 3) :
    matrix ((|b.eval t|^3)⁻¹ • fderiv ℝ (field p q) (rational a b t)) i j =
      ∑ k, (block p q a b k i j).eval t * (square a b p k).eval t ^ (-(5:ℝ)/2) := by
  rw [matrix, Matrix.of_apply, smul_apply, fderiv_field off, jacobian_apply,
    real_inner_smul_left, sum_inner, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have coord (r) : (offset a b p k r).eval t = b.eval t * (rational a b t - p k) r :=
    congrArg (fun x : Space => x r) (offset_eval ht p k)
  rw [square_eval ht, inverse_power (k := 5) (e := -5 / 2)
    (mul_nonneg (abs_nonneg _) dist_nonneg) (by norm_num)]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  simp only [block, Matrix.of_apply, eval_mul, eval_sub, eval_C, square_eval ht, coord,
    EuclideanSpace.inner_single_right, PiLp.single_apply, conj_trivial, one_mul, mul_pow, sq_abs]
  have hd := dist_ne_zero.mpr (off k)
  have h := abs_ne_zero.mpr ht
  field_simp
  rw [sq_abs]
  ring

/-- Each of the three row indices selects a site independently. -/
theorem expansion (ht : b.eval t ≠ 0) (off : ∀ k, rational a b t ≠ p k) (q : Fin n → ℝ) :
    (|b.eval t|^9)⁻¹ * (fderiv ℝ (field p q) (rational a b t)).det =
      ∑ v : Fin 3 → Fin n, (mixed (block p q a b) v).eval t *
        (product (square a b p) v).eval t ^ (-(5:ℝ)/2) := by
  have h := expand (M := block p q a b) (-(5:ℝ)/2)
    ((positive_iff ht).mpr off) (entry ht off q)
  rwa [det_matrix, Index.det_scale, inv_pow, ← pow_mul, show 3*3 = 9 by decide] at h

end
end Max.Hypotheses.PolyMax.Discriminant
