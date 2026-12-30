import Max.Hypotheses.PolyMax.Projective.Marked.Weights

/-! # Reversing the adjustment at an upper root -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Marked

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {u : ℂ} {α : ℝ} {Q : ℝ[X]}

private theorem undo (hu : 0 < u.im) (Q : ℝ[X]) (c : Fin (n+1) → ℝ) (α : ℝ)
    (j : Fin (n+1)) :
    (↑(adjusted t c u j / Q.eval (t j)^α) : ℂ) * ((t j : ℂ)-u) * ((t j : ℂ)-conj u) =
    ↑(‖(t 0 : ℂ)-u‖^2) * ↑(c j / Q.eval (t j)^α) := by
  rw [mul_assoc,show (t j : ℂ)-conj u = conj ((t j : ℂ)-u) by simp,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have h := pow_ne_zero 2 (norm_ne_zero_iff.mpr (off_real hu (t j)))
  unfold adjusted
  rw [div_mul_eq_mul_div,mul_assoc,div_mul_cancel₀ _ h,mul_comm (c j),mul_div_assoc]

theorem restore (hu : 0 < u.im) (ha : 0 < a)
    (root : (Q.map Complex.ofRealHom).eval u = 0)
    (sol : Q ∈ solutions t (adjusted t c u) α a) :
    (Q,u) ∈ contacts t c α a := by
  obtain ⟨monic,size,pos,mom⟩ := sol
  have nz := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (off_real hu (t 0))))
  refine ⟨monic,size,pos,hu,root,?_,?_⟩
  · have eq := mom.poly (P := X - C (conj u)) (by simp; omega)
    apply mul_left_cancel₀ nz
    rw [mul_zero,mul_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) eq
    rw [← mul_div_assoc,← undo hu Q c α j,eval_sub,eval_X,eval_C,
      mul_right_comm,mul_div_cancel_right₀ _ (off_real hu _)]
  intro k hk
  let P := (X - C u) * (X - C (conj u)) * X^k
  have h : P.natDegree < 2*a := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C,natDegree_X_sub_C]
    omega
  have eq := mom.poly h
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ nz
  rw [Complex.ofReal_zero,mul_zero,Complex.ofReal_sum,mul_sum]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) eq
  rw [← div_mul_eq_mul_div,Complex.ofReal_mul,← mul_assoc,← undo hu Q c α j]
  simp only [P,eval_mul,eval_sub,eval_X,eval_C,eval_pow,Complex.ofReal_pow,mul_assoc]

end
end Max.Hypotheses.PolyMax.Projective.Moments.Marked
