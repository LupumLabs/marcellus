import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalSource

/-! # Differentiating a normalized sum with moving weights

The nonnegative weights add to one. Their derivatives are charged
through the sum of their absolute values, so neither the precision
nor the normalizing factor loses a factor of the site count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalMix

open RayRationalJet Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {x v : Space} {R a : ℝ} {w g : Fin n → Space → ℝ}

theorem convex (ha : 0 ≤ a) (hw : ∀ i, DifferentiableAt ℝ (w i) x)
    (nn : ∀ i, 0 ≤ w i x) (mass : ∑ i, w i x = 1)
    (budget : ∑ i, |fderiv ℝ (w i) x v| ≤ R)
    (terms : ∀ i, Bound x v R (g i) a) :
    Bound x v R (fun y => ∑ i, w i y * g i y) (2*a) := by
  have part (i) : DifferentiableAt ℝ (fun y => w i y * g i y) x :=
    (hw i).mul (terms i).diff
  refine ⟨DifferentiableAt.fun_sum (fun i _ => part i),?_,?_⟩
  · have le (i) : |w i x * g i x| ≤ w i x * a := by
      rw [abs_mul,abs_of_nonneg (nn i)]
      exact mul_le_mul_of_nonneg_left (terms i).size (nn i)
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun i _ => le i)).trans
    rw [← sum_mul,mass]
    linarith only [ha]
  rw [fderiv_fun_sum (fun i _ => part i),_root_.sum_apply]
  have le (i) : |fderiv ℝ (fun y => w i y * g i y) x v| ≤
      w i x * (a*R) + a * |fderiv ℝ (w i) x v| := by
    rw [fderiv_fun_mul (hw i) (terms i).diff,_root_.add_apply,_root_.smul_apply,
      _root_.smul_apply,smul_eq_mul,smul_eq_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (nn i)]
    exact add_le_add (mul_le_mul_of_nonneg_left (terms i).rate (nn i))
      (mul_le_mul_of_nonneg_right (terms i).size (abs_nonneg _))
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _ => le i)).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum,mass]
  linarith only [mul_le_mul_of_nonneg_left budget ha]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalMix
