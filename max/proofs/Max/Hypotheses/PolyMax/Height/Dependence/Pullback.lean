import Max.Hypotheses.PolyMax.Height.Dependence.Box
import Max.Hypotheses.PolyMax.Height.Dependence.Dimension

/-! # Clearing denominators in an exponent box

Each coordinate has its own numerator and denominator. Complement the
exponent in each coordinate before multiplying, so all monomials acquire
the same denominator.
-/

namespace Max.Hypotheses.PolyMax.Height.Dependence

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {σ τ : Type} [Fintype τ] {d D B : ℕ} {P R : τ → Poly σ}

def pull (P R : τ → Poly σ) (e : Box τ D) : Poly σ :=
  ∏ i, P i ^ (e i).val * R i ^ (D - (e i).val)

theorem pull_degree (dp : ∀ i, (P i).totalDegree ≤ d) (dr : ∀ i, (R i).totalDegree ≤ d)
    (e : Box τ D) : (pull P R e).totalDegree ≤ Fintype.card τ * d * D := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [mul_assoc,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (dp i)))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (dr i)))).trans_eq ?_
  rw [← add_mul,Nat.add_sub_of_le (e i).isLt.le,mul_comm]

theorem pull_weight (sp : ∀ i, weight (P i) ≤ 2^B) (sr : ∀ i, weight (R i) ≤ 2^B)
    (e : Box τ D) : weight (pull P R e) ≤ 2^(B*(Fintype.card τ * D)) := by
  refine (weight_prod_le _ _).trans ?_
  have eq : 2^(B*(Fintype.card τ * D)) = ∏ _ : τ, (2^B : ℕ)^D := by
    rw [prod_const,card_univ,← pow_mul,← pow_mul,mul_comm D]
  rw [eq]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => (weight_mul_le _ _).trans ?_
  refine (Nat.mul_le_mul ((weight_pow_le _ _).trans (Nat.pow_le_pow_left (sp i) _))
    ((weight_pow_le _ _).trans (Nat.pow_le_pow_left (sr i) _))).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le (e i).isLt.le]

private theorem value_pull {x : σ → ℝ} {y : τ → ℝ} {s : τ → ℕ}
    (eq : ∀ i, value (P i) x = value (R i) x * y i ^ s i) (e : Box τ D) :
    value (pull P R e) x =
      (∏ i, value (R i) x ^ D) * ∏ i, y i ^ exponent s e i := by
  rw [pull,value_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [value_mul,value_pow,value_pow,eq,mul_pow,mul_right_comm,← pow_add,
    Nat.add_sub_of_le (e i).isLt.le,exponent_apply,pow_mul]

theorem clear [DecidableEq τ] {x : σ → ℝ} {y : τ → ℝ} {s : τ → ℕ}
    (eq : ∀ i, value (P i) x = value (R i) x * y i ^ s i)
    (nz : ∀ i, value (R i) x ≠ 0) (c : Box τ D → ℤ)
    (zero : value (∑ e, C (c e) * pull P R e) x = 0) :
    value (build s c) y = 0 := by
  have nn : (∏ i, value (R i) x ^ D) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (nz i)
  apply (mul_eq_zero.mp (show (∏ i, value (R i) x ^ D) * value (build s c) y = 0 from ?_)).resolve_left nn
  rw [← zero,build,value_sum,mul_sum,value_sum]
  exact sum_congr rfl fun e _ => by rw [value_monomial,value_mul,value_C,value_pull eq,mul_left_comm]

end
end Max.Hypotheses.PolyMax.Height.Dependence
