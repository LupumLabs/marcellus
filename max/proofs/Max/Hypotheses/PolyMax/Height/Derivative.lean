import Max.Hypotheses.PolyMax.Height.Dependence.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Degree, coefficient weight and real partial derivatives

Differentiating a monomial lowers its degree by one or kills it.
Its coefficient is multiplied by at most the original total degree.
On the unit cube these algebraic estimates also bound the coordinate
derivatives of the real-valued polynomial.
-/

namespace Max.Hypotheses.PolyMax.Height

open Finset MvPolynomial

set_option autoImplicit false

variable {ι : Type}

theorem totalDegree_pderiv_le_pred (p : Poly ι) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  rw [pderiv_monomial]
  by_cases h : e i = 0
  · simp [h]
  refine (totalDegree_monomial_le _ _).trans ?_
  have deg := le_totalDegree he
  conv_lhs at deg => rw [← Finsupp.sub_add_single_one_cancel h,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl]
  exact Nat.le_sub_one_of_lt deg

theorem totalDegree_pderiv_le (p : Poly ι) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree :=
  (totalDegree_pderiv_le_pred p i).trans (Nat.sub_le _ _)

theorem weight_pderiv_le (p : Poly ι) (i : ι) :
    weight (pderiv i p) ≤ p.totalDegree * weight p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (weight_sum_le _ _).trans ?_
  rw [weight, mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [pderiv_monomial, weight_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (degreeOf_le_iff.mp (degreeOf_le_totalDegree p i) e he)

variable [Fintype ι]

theorem abs_value_le_weight (p : Poly ι) {x : ι → ℝ} (hx : ‖x‖ ≤ 1) :
    |value p x| ≤ weight p := by
  conv_lhs => rw [p.as_sum, value_sum]
  rw [weight, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [value_monomial, abs_mul, abs_prod, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) (prod_le_one (fun _ _ => abs_nonneg _) ?_)
  intro i _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm x i).trans hx))

theorem differentiable_value (p : Poly ι) : Differentiable ℝ (value p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show value (C c : Poly ι) = fun _ => (c : ℝ) from funext (value_C c)]
    exact differentiable_const _
  | add f g hf hg =>
    rw [show value (f + g) = value f + value g from funext (value_add f g)]
    exact hf.add hg
  | mul_X f j hf =>
    rw [show value (f * X j) = value f * value (X j) from funext (value_mul f (X j)),
      show value (X j) = fun z => z j from funext (value_X j)]
    exact hf.mul (differentiable_apply j)

variable [DecidableEq ι]

theorem fderiv_value_single (p : Poly ι) (x : ι → ℝ) (i : ι) :
    fderiv ℝ (value p) x (Pi.single i 1) = value (pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show value (C c : Poly ι) = fun _ => (c : ℝ) from funext (value_C c)]
    simp
  | add f g hf hg =>
    rw [show value (f + g) = value f + value g from funext (value_add f g),
      fderiv_add (differentiable_value f x) (differentiable_value g x)]
    simp only [add_apply, hf, hg, map_add, value_add]
  | mul_X f j hf =>
    have dX : fderiv ℝ (value (X j)) x (Pi.single i 1) = value (pderiv i (X j)) x := by
      rw [show value (X j) = fun z => z j from funext (value_X j),
        (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
      by_cases h : j = i <;> simp [h]
    rw [show value (f * X j) = value f * value (X j) from funext (value_mul f (X j)),
      fderiv_mul (differentiable_value f x) (differentiable_value (X j) x)]
    simp only [add_apply, smul_apply,
      smul_eq_mul, hf, dX, pderiv_mul, value_add, value_mul, add_comm, mul_comm]

theorem abs_fderiv_value_single_le (p : Poly ι) {x : ι → ℝ} (hx : ‖x‖ ≤ 1) (i : ι) :
    |fderiv ℝ (value p) x (Pi.single i 1)| ≤ ((p.totalDegree * weight p : ℕ) : ℝ) := by
  rw [fderiv_value_single]
  exact (abs_value_le_weight _ hx).trans (Nat.cast_le.mpr (weight_pderiv_le p i))

end Max.Hypotheses.PolyMax.Height
