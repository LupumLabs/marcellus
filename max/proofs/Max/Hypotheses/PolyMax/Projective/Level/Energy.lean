import Max.Hypotheses.PolyMax.Projective.Level.Transport

/-! # An energy with gradient proportional to the rows -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q P : ℝ[X]}

/-- The weighted sum with one power of Q removed. -/
def energy (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) : ℝ :=
  ∑ j, c j / (Q.eval (t j))^(α-1)

private theorem test (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) {R : ℝ[X]} {k : ℕ}
    (small : R.natDegree < k) :
    ∑ j, c j / (Q.eval (t j))^α * R.eval (t j) =
      ∑ i ∈ range k, R.coeff i * moment t c α Q i := by
  rw [sum_eval t _ R small]
  refine sum_congr rfl fun i _ => ?_
  rw [moment]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- The gradient of the energy in the coefficients is 1-α times the moments. -/
theorem energy_hasDerivAt (pos : ∀ j, 0 < Q.eval (t j)) {k : ℕ} (small : P.natDegree < k) :
    HasDerivAt (fun u : ℝ => energy t c α (Q + C u * P))
      ((1-α) * ∑ i ∈ range k, P.coeff i * moment t c α Q i) 0 := by
  have h := row_hasDerivAt (c := c) (α := α-1) (P := P) pos 0
  simp only [pow_zero,mul_one] at h
  refine h.congr_deriv ?_
  rw [← test t c α Q small,drift,sub_add_cancel]
  simp only [pow_zero,mul_one]
  rw [neg_sub]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- On a level the energy moves only with the top coefficient, at 1-α times
the missing row. -/
theorem energy_level (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (deg : P.natDegree < 2*a+2) :
    HasDerivAt (fun u : ℝ => energy t c α (Q + C u * P))
      ((1-α) * (P.coeff (2*a+1) * top t c α a Q)) 0 := by
  obtain ⟨-,-,pos,rows⟩ := h
  refine (energy_hasDerivAt (fun j => pos (t j)) deg).congr_deriv ?_
  rw [sum_range_succ,sum_eq_zero fun i hi => by
    rw [moment,rows i (mem_range.mp hi),mul_zero],zero_add,top_eq]

/-- On a level the energy is the next row corrected by the missing one. -/
theorem energy_eq (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) :
    energy t c α Q = moment t c α Q (2*a+2) + Q.coeff (2*a+1) * top t c α a Q := by
  obtain ⟨monic,size,pos,rows⟩ := h
  have lead : Q.coeff (2*a+2) = 1 := by
    rw [show 2*a+2 = Q.natDegree by omega,coeff_natDegree,monic.leadingCoeff]
  have split : energy t c α Q = ∑ j, c j / (Q.eval (t j))^α * Q.eval (t j) :=
    sum_congr rfl fun j _ => by
      rw [Real.rpow_sub_one (pos (t j)).ne']
      field_simp
  rw [split,test t c α Q (show Q.natDegree < 2*a+3 by omega),sum_range_succ,sum_range_succ,
    sum_eq_zero fun i hi => by rw [moment,rows i (mem_range.mp hi),mul_zero],zero_add,lead,
    one_mul,top_eq,add_comm]

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
