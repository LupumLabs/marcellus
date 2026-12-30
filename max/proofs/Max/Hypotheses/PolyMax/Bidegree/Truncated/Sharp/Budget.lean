import Max.Hypotheses.PolyMax.Bidegree.Model

/-! # The full coefficient matched by the truncated sum -/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp

open Polynomial

set_option autoImplicit false

/-- At high degree every spatial selection among the m binary rows
leaves two choices for each other row. -/
def total (t a m : ℕ) : ℕ :=
  2^(t+1) * ∑ k ∈ Finset.range 4, Nat.choose 3 k * a^(3-k) * 3^k *
    (m.choose k * 2^(m-k))

private theorem force_coeff (a : ℕ) (P : ℕ[X]) :
    (((C a * X + C 3)^3) * P).coeff 3 =
      ∑ k ∈ Finset.range 4, Nat.choose 3 k * a^(3-k) * 3^k * P.coeff k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [pow_succ, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, Nat.choose]
  ring

theorem budget_eq {Q F β : Type} [Fintype Q] [Fintype F] [Fintype β] {t a : ℕ}
    (hq : Fintype.card Q = t+1) (hf : Fintype.card F = 3)
    (d : (Q ⊕ F) ⊕ β → Degree)
    (d0 : ∀ i, d (.inl (.inl i)) = (2,0)) (d1 : ∀ i, d (.inl (.inr i)) = (a,3))
    (d2 : ∀ i, d (.inr i) = (1,2)) :
    budget d (t+4) = total t a (Fintype.card β) := by
  unfold budget
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [d0,d1,d2,factor,map_one,map_zero,one_mul,add_zero,
    Finset.prod_const,Finset.card_univ,hq,hf]
  rw [mul_pow, mul_assoc, mul_assoc, ← map_pow, coeff_C_mul,
    show t+4 = 3+(t+1) by omega, coeff_X_pow_mul, force_coeff, total]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_X_add_C_pow,Nat.cast_id,mul_comm (2 ^ (Fintype.card β-k))]

end Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp
