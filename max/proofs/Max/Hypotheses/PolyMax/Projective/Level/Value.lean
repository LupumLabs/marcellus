import Max.Hypotheses.PolyMax.Projective.Level.Cut
import Max.Hypotheses.PolyMax.Projective.Level.Dual

/-! # Values of a coefficient with two more nodes than rows

A coefficient of a polynomial of degree less than the number of nodes is a
fixed combination of its node values. For a monic polynomial the condition
that a lower coefficient has a given value is therefore a nonzero linear
condition on the node values, and `cut` applies. So with two more nodes than
rows every lower coefficient takes every value on fewer solutions than nodes.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {k b a : ℕ} {α : ℝ}

/-- With k rows on k+2 distinct nodes with nonzero charges, positive exponent and degree
2b at most k+1, each coefficient of degree below 2b takes every value on at most k+1
solutions. -/
theorem coeff_count {t c : Fin (k+2) → ℝ} (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0)
    (hα : 0 < α) (small : 2*b < k+2) {i : ℕ} (lt : i < 2*b) (e : ℝ) :
    {Q ∈ Phase.rows t c α b k | Q.coeff i = e}.encard ≤ (k+1 : ℕ) := by
  let A : Fin (k+2) → ℝ := fun j =>
    (Lagrange.basis univ t j).coeff i - e * (Lagrange.basis univ t j).coeff (2*b)
  have value {R : ℝ[X]} (deg : R.natDegree < k+2) :
      ∑ j, A j * R.eval (t j) = R.coeff i - e * R.coeff (2*b) := by
    rw [coeff_nodes inj deg i,coeff_nodes inj deg (2*b),mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have ne : A ≠ 0 := by
    intro zero
    have one := value (R := X^i) (by rw [natDegree_X_pow]; omega)
    rw [zero] at one
    simp [coeff_X_pow,lt.ne'] at one
  have sub : {Q ∈ Phase.rows t c α b k | Q.coeff i = e} ⊆
      {Q ∈ Phase.rows t c α b k | ∑ j, A j * Q.eval (t j) = 0} := by
    rintro Q ⟨h,eq⟩
    refine ⟨h,?_⟩
    rw [value (by rw [h.2.1]; exact small),eq,← h.2.1,h.1.coeff_natDegree,mul_one,sub_self]
  exact (Set.encard_le_encard sub).trans (cut inj nz hα small ne)

/-- With 2a+3 distinct nodes, nonzero charges and positive exponent, the coefficient of
degree 2a+1 takes every value on at most 2a+2 points of the first 2a+1 rows. -/
theorem top_count {t c : Fin (2*a+1+2) → ℝ} (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0)
    (hα : 0 < α) (e : ℝ) :
    {Q ∈ Phase.rows t c α (a+1) (2*a+1) | Q.coeff (2*a+1) = e}.encard ≤ (2*a+2 : ℕ) :=
  coeff_count inj nz hα (by omega) (by omega) e

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
