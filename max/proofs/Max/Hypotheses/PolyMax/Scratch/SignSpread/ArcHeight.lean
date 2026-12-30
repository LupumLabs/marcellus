import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcCoordinates

/-! # Exact demanded charge on both signs of the rational denominator

Use the original charges in the sum. The moving site's contribution
removes its old strength, so the scalar obtained is the increment.
The derivative row uses the very same inverse-distance bases as the
original field, with no choice of algebraic sheet.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcHeight

open Electrostatics Curve Polynomial Finset ArcCoordinates ArcDerivative

set_option autoImplicit false
noncomputable section


open scoped RealInnerProductSpace

variable {n : ℕ} {a : Coordinates} {b : ℝ[X]} {t : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

def height (a : Coordinates) (b : ℝ[X]) (p : Fin n → Space) (q : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :=
  ∑ j, q j * term (square a b p i) (dot a b p i j) (square a b p j) t

def coeff (a : Coordinates) (b : ℝ[X]) (p : Fin n → Space) (q : Fin n → ℝ)
    (i j : Fin n) :=
  C (q j) * row (square a b p i) (dot a b p i j) (square a b p j)

def tests (a : Coordinates) (b : ℝ[X]) (p : Fin n → Space) (q : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :=
  ∑ j, (coeff a b p q i j).eval t * (square a b p j).eval t ^ (-(5:ℝ)/2)

def multiplier (a : Coordinates) (b : ℝ[X]) (p : Fin n → Space) (i : Fin n) (t : ℝ) :=
  -1/(2*Real.sqrt ((square a b p i).eval t))

theorem evaluate (ht : b.eval t ≠ 0) (q : Fin n → ℝ) (i : Fin n) :
    height a b p q i t = Polar.increment p q i (rational a b t) := by
  rw [height,Polar.increment,field,inner_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [term,square_eval ht,dot_eval ht,square_eval ht,real_inner_smul_right,weight,
    inverse_power (k := 3) (e := -3/2) (mul_nonneg (abs_nonneg _) dist_nonneg) (by norm_num),
    Real.sqrt_sq (mul_nonneg (abs_nonneg _) dist_nonneg)]
  rw [← sq_abs (b.eval t),mul_pow]
  simp only [mul_inv_rev,div_eq_mul_inv]
  have nz := abs_ne_zero.mpr ht
  field_simp

theorem slope (h : t ∈ Positive (square a b p)) (q : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (height a b p q i) (multiplier a b p i t * tests a b p q i t) t := by
  have k (j) (_ : j ∈ (univ : Finset (Fin n))) :=
    (ArcDerivative.one (N := dot a b p i j) (h i) (h j)).const_mul (q j)
  convert HasDerivAt.fun_sum k using 1 <;> try rfl
  rw [tests,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [coeff,eval_mul,eval_C,multiplier]
  ring

theorem good (h : t ∈ Positive (square a b p)) (i : Fin n) : multiplier a b p i t ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (h i)).ne')

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcHeight
