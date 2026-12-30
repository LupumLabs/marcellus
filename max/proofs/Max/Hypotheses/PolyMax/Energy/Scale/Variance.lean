import Max.Hypotheses.PolyMax.Energy.Scale.Moments

/-! # Two scalar variance inequalities for the normalized moments -/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

theorem radial_le (k : ℕ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    ‖radial k p q x‖ ≤ moment (k+1) p q x := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := dist_pos.mpr (away i)
  rw [norm_smul, Real.norm_of_nonneg (div_pos (pos i) (by positivity)).le,
    ← dist_eq_norm, pow_succ _ (k+1)]
  exact le_of_eq (by field_simp)

theorem moment_variance (k j : ℕ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    moment (k+j) p q x ^ 2 / moment k p q x ≤ moment (k+j+j) p q x := by
  have h (i) (_ : i ∈ Finset.univ) : 0 < q i / dist x (p i)^k :=
    div_pos (pos i) (pow_pos (dist_pos.mpr (away i)) k)
  refine (Finset.sq_sum_div_le_sum_sq_div _ (fun i => q i / dist x (p i)^(k+j)) h).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  have := pos i
  have := dist_pos.mpr (away i)
  simp only [pow_add]
  field_simp

variable [NeZero n]

theorem axis_sq_le (k : ℕ) (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    ‖axis k p q x‖ ^ 2 ≤ moment (k+2) p q x / moment k p q x := by
  have h := moment_pos k pos away
  rw [axis, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
    div_pow, sq (moment k p q x), ← div_div]
  apply div_le_div_of_nonneg_right _ h.le
  exact (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (radial_le k pos away) 2) h.le).trans
    (moment_variance k 1 pos away)

theorem axis_one_sq_le (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    ‖axis 1 p q x‖ ^ 2 ≤ moment 5 p q x / moment 3 p q x := by
  have h := moment_variance 1 2 pos away
  apply (axis_sq_le 1 pos away).trans
  rw [le_div_iff₀ (moment_pos 3 pos away)]
  rw [div_mul_eq_mul_div, ← sq]
  exact h

theorem root_le (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    √‖field p q x‖ * U p q x ≤ W p q x := by
  have h := axis_sq_le 1 pos away
  have v := potential_pos pos away
  have w := W_pos pos away
  have l : ‖field p q x‖ / Kelvin.potential p q x ≤ W p q x := by
    rw [axis, moment_one, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div] at h
    exact (Real.le_sqrt (by positivity) (div_pos (moment_pos 3 pos away) v).le).mpr h
  rw [U_eq q away, ← Real.sqrt_mul (norm_nonneg _), Real.sqrt_le_left w.le]
  rw [← mul_div_assoc, mul_comm ‖field p q x‖, mul_div_assoc, sq]
  exact mul_le_mul_of_nonneg_left l w.le

end
end Max.Hypotheses.PolyMax.Energy.Scale
