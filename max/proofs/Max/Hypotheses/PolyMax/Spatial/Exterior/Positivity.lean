import Max.Hypotheses.PolyMax.Spatial.Exterior.Latitude

/-! # Nondegenerate square tests for each Fourier mode

The image of the latitude change of variables can extend past 1.
One extra factor 1−t in the odd modes restores a nonnegative weight
on its entire image. On (−1,1) every weight is strictly positive.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Electrostatics Finset Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def correction (r : ℝ) (k : ℕ) : ℝ[X] := distancePoly r * (1-X)^(k%2)

theorem correction_degree (r : ℝ) (k : ℕ) : (correction r k).natDegree ≤ 1+k%2 := by
  have h : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have g : (distancePoly r).natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact natDegree_mul_le_of_le g (by simpa using natDegree_pow_le_of_le (k%2) h)

private def square (k : ℕ) (P : ℝ[X]) := (1-X)^(k%2) * (1-X^2)^k * P^2

private theorem square_degree (k : ℕ) (P : ℝ[X]) :
    (square k P).natDegree ≤ k%2 + k*2 + 2*P.natDegree := by
  apply natDegree_mul_le_of_le _ natDegree_pow_le
  have h₁ : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h₂ : (1 - X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
  exact natDegree_mul_le_of_le (by simpa using natDegree_pow_le_of_le (k%2) h₁)
    (natDegree_pow_le_of_le k h₂)

private theorem square_nonneg (k : ℕ) (P : ℝ[X]) {t : ℝ} (ht : -1 ≤ t) :
    0 ≤ (square k P).eval t := by
  have h : Even (k%2+k) := ⟨k%2 + k/2, by omega⟩
  simp only [square, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  rw [show 1 - t^2 = (1-t)*(1+t) by ring, mul_pow, ← mul_assoc, ← pow_add]
  exact mul_nonneg (mul_nonneg (h.pow_nonneg _) (pow_nonneg (by linarith) _)) (sq_nonneg _)

private theorem square_pos {r : ℝ} (hr : 0 < r) (k : ℕ) {P : ℝ[X]} (hP : P ≠ 0) :
    0 < ∫ t in (-1:ℝ)..1, (square k P).eval (bend r t) := by
  apply intervalIntegral.integral_pos (by norm_num)
    ((square k P).continuous.comp (continuous_bend r)).continuousOn
  · intro t ht
    apply square_nonneg
    have h : 0 ≤ 1 - t^2 := by nlinarith [ht.1, ht.2]
    exact ht.1.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) h))
  have nonzero : ∃ u ∈ Set.Ioo (-1:ℝ) 1, P.eval u ≠ 0 := by
    by_contra! hz
    refine hP (eq_of_infinite_eval_eq P 0 ((Set.Ioo_infinite (by norm_num : (-1:ℝ) < 1)).mono ?_))
    intro u hu
    exact (hz u hu).trans eval_zero.symm
  obtain ⟨u, hu, ne⟩ := nonzero
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
    (continuous_bend r).continuousOn (show u ∈ Set.Icc (bend r (-1)) (bend r 1) by
      simpa [bend] using Set.Ioo_subset_Icc_self hu)
  refine ⟨t, ht, ?_⟩
  change 0 < (square k P).eval (bend r t)
  simp only [et, square, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  have h : 0 < 1 - u^2 := by nlinarith [hu.1, hu.2]
  have l := sub_pos.mpr hu.2
  positivity

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ} {a : Space}
  {d k : ℕ} {r : ℝ}

theorem square_negative (unit : ∀ i, ‖p i‖ = 1) (ha : ‖a‖ = 1)
    (h : Rule p w (r • a) d) (hr : 1 < r) (mass : ∑ i, w i ≠ 0)
    {P : ℝ[X]} (deg : k%2 + k*2 + 2*P.natDegree < d)
    (ne : P ≠ 0) : (∑ i, w i) *
      (∑ i, w i * ((correction r k).eval ⟪a,p i⟫ * (1-⟪a,p i⟫^2)^k *
        (P.eval ⟪a,p i⟫)^2)) < 0 := by
  have pos : 0 < r := by linarith
  have eq := (axial unit ha h).bend_formula ha pos (square k P)
    ((square_degree k P).trans_lt deg)
  have neg := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero mass) (by nlinarith : 1-r^2 < 0))
    (square_pos pos k ne)
  rw [sq, mul_assoc (∑ i, w i) (∑ i, w i), mul_assoc (∑ i, w i), ← eq] at neg
  change (∑ i, w i) * (2 * (∑ i, w i * (distancePoly r * square k P).eval ⟪a,p i⟫)) < 0 at neg
  rw [mul_left_comm] at neg
  simp only [square, correction, eval_mul, eval_pow, eval_sub, eval_one, eval_X, mul_assoc]
    at neg ⊢
  exact neg_of_mul_neg_right neg (by norm_num)

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
