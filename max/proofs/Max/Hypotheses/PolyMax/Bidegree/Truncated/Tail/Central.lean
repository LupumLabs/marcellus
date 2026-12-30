import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-! # A central binomial bound with integer constants -/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

set_option autoImplicit false

private theorem even_bound (k : ℕ) :
    (3*k+1) * k.centralBinom^2 ≤ (2^(2*k))^2 := by
  induction k with
  | zero => simp [Nat.centralBinom_zero]
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
    calc
      _ = (3*(k+1)+1) * ((k+1) * (k+1).centralBinom)^2 := by ring
      _ = (3*(k+1)+1) * (2*(2*k+1))^2 * k.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ,mul_pow,mul_assoc]
      _ ≤ (k+1)^2 * 16 * (3*k+1) * k.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ ≤ (k+1)^2 * 16 * (2^(2*k))^2 := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.mul_succ 2 k,pow_add]; ring

private theorem middle_sq (r : ℕ) :
    (3*r+2) * (r.choose (r/2))^2 ≤ 2 * (2^r)^2 := by
  let k := r/2
  rcases show r = 2*k ∨ r = 2*k+1 by dsimp [k]; omega with e|e
  · change (3*r+2) * (r.choose k)^2 ≤ _
    rw [e,show 3*(2*k)+2 = 2 * (3*k+1) by ring,mul_assoc]
    exact Nat.mul_le_mul_left 2 (even_bound k)
  change (3*r+2) * (r.choose k)^2 ≤ _
  have cen : (k+1).centralBinom = 2 * (2*k+1).choose k := by
    have sym := Nat.choose_symm (show k ≤ 2*k+1 by omega)
    rw [show 2*k+1-k = k+1 by omega] at sym
    rw [Nat.centralBinom_eq_two_mul_choose,show 2*(k+1) = 2*k+1+1 by omega,
      Nat.choose_succ_succ',sym,← two_mul]
  have next := even_bound (k+1)
  rw [cen,show 2*(k+1) = (2*k+1)+1 by omega,pow_succ 2 (2*k+1)] at next
  rw [e]
  nlinarith [sq_nonneg ((2*k+1).choose k)]

/-- The extra factor r+1 will come from choosing the three spatial rows.
The upper integer square root keeps the bound free of real casts. -/
theorem central_bound (r : ℕ) :
    6 * (r+1) * r.choose (r/2) ≤ 5 * ((r+4).sqrt+1) * 2^r := by
  have sq : (6 * (r+1) * r.choose (r/2))^2 ≤ (5 * ((r+4).sqrt+1) * 2^r)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    calc
      _ = 72 * (r+1)^2 * (r.choose (r/2))^2 := by ring
      _ ≤ 25 * (r+4) * (3*r+2) * (r.choose (r/2))^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ ≤ 25 * (r+4) * (2 * (2^r)^2) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (middle_sq r)
      _ ≤ 25 * ((r+4).sqrt+1)^2 * (2 * (2^r)^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' _).le)
      _ = _ := by ring
  by_contra! bad
  rw [pow_two, pow_two] at sq
  exact (not_lt_of_ge sq) (Nat.mul_lt_mul_of_lt_of_lt bad bad)

end Max.Hypotheses.PolyMax.Bidegree.Truncated
