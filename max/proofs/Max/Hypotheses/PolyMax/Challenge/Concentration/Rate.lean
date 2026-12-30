import Max.Hypotheses.PolyMax.Challenge.Concentration

/-! # An explicit rate below the cubic times the number of signings -/

namespace Max.Hypotheses.PolyMax.Challenge

open Bidegree.Truncated
open Sheet.Orthant (order)

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

private theorem base (r : ℕ) :
    2 + 48 * (6*(26+4*r)+12) ≤ 8192*2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ 2 r]
    linarith only [ih,Nat.zero_le r]

private theorem dyadic (r m : ℕ) (hm : 26+4*r ≤ m) :
    (1 + 48*2^r*(6*m+12))^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have first : 1 + 48*2^r*(6*(26+4*r)+12) ≤ 8192*2^(2*r) := by
      rw [two_mul,pow_add]
      linarith only [Nat.mul_le_mul_left (2^r) (base r),Nat.two_pow_pos r]
    refine (Nat.pow_le_pow_left first 2).trans_eq ?_
    rw [mul_pow,← pow_mul,show 2*r*2 = 4*r by ring,pow_add]
    rfl
  | succ m le ih =>
    let A := 1 + 48*2^r*(6*m+12)
    let B := 1 + 48*2^r*(6*(m+1)+12)
    have h : 3*B ≤ 4*A := by
      unfold A B
      linarith only [Nat.mul_le_mul_left (2^r) le,Nat.zero_le (r * 2^r),Nat.two_pow_pos r]
    change B^2 ≤ _
    change A^2 ≤ _ at ih
    rw [pow_succ 2 m]
    linarith only [Nat.pow_le_pow_left h 2,ih,Nat.zero_le (2^m)]

/-- After 2^(26+4r) sites even the simplified bound costs less than
one part in 4·2^r of the cubic times the number of signings. -/
theorem concentration_rate {r : ℕ} (hn : 2^(26+4*r) ≤ n) :
    4 * 2^r * (12 * 2^n * n^2 * (n.sqrt+1) * (order n+2)) < 2^n * n^3 := by
  have hn' := (Nat.two_pow_pos _).trans_le hn
  have h := (dyadic r (Nat.log 2 n) (Nat.le_log_of_pow_le (by decide) hn)).trans
    (Nat.pow_log_le_self 2 hn'.ne')
  have small : 1 + 48*2^r*(order n+2) ≤ n.sqrt := by
    unfold order
    rw [show 2*(3*(Nat.log 2 n+1)+2)+2 = 6*Nat.log 2 n+12 by ring]
    exact Nat.le_sqrt'.mpr h
  have lt : 48*2^r*(n.sqrt+1)*(order n+2) < n := by
    linarith only [Nat.mul_le_mul_left (n.sqrt+1) small,Nat.sqrt_le' n]
  linarith only [Nat.mul_lt_mul_of_pos_left lt (by positivity : 0 < 2^n*n^2)]

theorem concentration_improves (hn : 2^26 ≤ n) :
    32 * (12 * 2^n * n^2 * (n.sqrt+1) * (order n+2)) <
      2^n * min (2 * Sheet.cubic n) (envelope n) := by
  have less := concentration_rate (r := 0) hn
  have eq := envelope_lt (by omega : 1226 ≤ n)
  rw [Sheet.cubic,min_eq_right eq.le]
  have le : 8*n^3 ≤ envelope n := by unfold envelope; omega
  linarith only [less,Nat.mul_le_mul_left (2^n) le]

open Filter in
/-- The exponential factor remains. After dividing by 2^n n^3, the
extremal count tends to zero. -/
theorem concentration_vanishes (c : ℕ) :
    ∀ᶠ n in atTop, c * maxCount n < 2^n * n^3 := by
  filter_upwards [eventually_ge_atTop (2^(26+4*c))] with n hn
  have hn' := (Nat.two_pow_pos _).trans_le hn
  have le : c ≤ 4*2^c := by have := Nat.lt_two_pow_self (n := c); omega
  exact (Nat.mul_le_mul le (concentration_bound hn')).trans_lt (concentration_rate hn)

end
end Max.Hypotheses.PolyMax.Challenge
