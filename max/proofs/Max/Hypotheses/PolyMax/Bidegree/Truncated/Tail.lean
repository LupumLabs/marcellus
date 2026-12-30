import Max.Hypotheses.PolyMax.Bidegree.Truncated.Tail.Polynomial

/-! # The leading term of the truncated relative-distance budget

With n=m+1 sites, the bound divided by 2^n n³ has upper limit at most
9/32. The error in the envelope comes from at most fourteen central
binomial coefficients and from the terminal spatial budgets.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

set_option autoImplicit false

/-- An integer upper bound on 32 times the truncated count divided by 2^n. -/
def envelope (n : ℕ) : ℕ :=
  9*n^3 + 210*n^2*(n.sqrt+1) + 3456*n^2 + 14112*n + 32864

/-- Explicit cubic leading term with an error of order n^(5/2). -/
theorem cut_le (m : ℕ) : 32 * cut m ((m+24)/2) ≤ 2^(m+1) * envelope (m+1) := by
  apply (Nat.mul_le_mul_left 32 (split_cost m ((m+24)/2))).trans
  unfold envelope
  rw [pow_succ 2 m]
  linarith only [main_term m]

/-- A sufficient crossover for the explicit envelope. -/
theorem envelope_lt {n : ℕ} (hn : 1226 ≤ n) : envelope n < 2 * (9*n^3+n-10) := by
  have a : 210*(n.sqrt+1) + 3456 + 12 ≤ 9*n := by
    by_cases small : n.sqrt ≤ 35
    · omega
    nlinarith [Nat.sqrt_le n]
  have b : 14112*n + 32864 < 12*n^2 := by
    nlinarith [Nat.mul_le_mul_right n hn]
  have lt : envelope n < 18*n^3 := by
    unfold envelope
    linarith only [Nat.mul_le_mul_left (n^2) a,b]
  omega

/-- At every site count from 1226 onward the truncated budget is strictly
smaller than the two-block budget corrected by the poles and infinity. -/
theorem cut_improves {n : ℕ} (hn : 1226 ≤ n) :
    16 * cut (n-1) ((n-1+24)/2) < 2^n * (9*n^3+n-10) := by
  have le := cut_le (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at le
  have lt := le.trans_lt (Nat.mul_lt_mul_of_pos_left (envelope_lt hn) (Nat.two_pow_pos n))
  rw [mul_left_comm (2^n) 2] at lt
  omega

end Max.Hypotheses.PolyMax.Bidegree.Truncated
