import Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp.Budget
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp.Reduction
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Tail.Central
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Tail.Half

/-! # A central window with linear spatial slack

Charge only the paths ending at ratio degree zero for the enlarged
spatial allowance. This saves a square root even if the force rows
and the extra spatial degrees both grow linearly in the number of
binary rows. The extra quadratics contribute the same power of two
to the truncated and the full dimensions.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp

open Finset

set_option autoImplicit false

variable {t a w m k h C : ℕ}

private theorem lower_half (hk : k ≤ 3) (ph : 2*h ≤ m+C) :
    2 * partialSum (m-k) h ≤ 2^(m-k) + (28+2*C) * m.choose (m/2) := by
  let r := m-k
  let b := (r+27)/2
  have le : h+1 ≤ b+1+C := by dsimp [b,r]; omega
  have extra : (∑ i ∈ range C, r.choose (b+1+i)) ≤ C * r.choose (r/2) := by
    simpa using sum_le_sum (s := range C) (fun i _ => Nat.choose_le_middle (b+1+i) r)
  have extend : partialSum r h ≤ partialSum r b + C * r.choose (r/2) := by
    unfold partialSum
    apply (sum_le_sum_of_subset (range_mono le)).trans
    rw [sum_range_add]
    exact Nat.add_le_add_left extra _
  have mid := (Nat.choose_le_choose (r/2) (show r ≤ m by dsimp [r]; omega)).trans
    (Nat.choose_le_middle _ _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left (28+2*C) mid) _)
  linarith only [extend,partialSum_half r]

private theorem twice_upper (w : ℕ) (hk : k ≤ 3) (ph : 2*h ≤ m+C) :
    2 * upper w m k h ≤ m.choose k * 2^(m-k) +
      (30+2*C) * (m+w).choose k * m.choose (m/2) := by
  have le := Nat.choose_le_choose k (show m ≤ m+w by omega)
  have a := Nat.mul_le_mul_left (m.choose k) (lower_half hk ph)
  have b := Nat.mul_le_mul_right (m.choose (m/2)) (Nat.mul_le_mul_left (28+2*C) le)
  have c := Nat.mul_le_mul_right (m.choose (m/2)) (Nat.sub_le ((m+w).choose k) (m.choose k))
  unfold upper
  linarith only [a,b,c]

private theorem product_bound (pa : a ≤ C*(m+1)) (pw : w ≤ C*(m+1)) (hk : k ≤ 3) :
    a^(3-k) * (m+w).choose k ≤ ((C+1)*(m+1))^3 := by
  have ca : a ≤ (C+1)*(m+1) := by rw [Nat.succ_mul]; omega
  have cw : m+w ≤ (C+1)*(m+1) := by rw [Nat.succ_mul]; omega
  have ch : (m+w).choose k ≤ (m+w)^k := by
    refine le_trans ?_ (Nat.descFactorial_le_pow _ _)
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ca (3-k))
    (ch.trans (Nat.pow_le_pow_left cw k))).trans ?_
  rw [← pow_add,Nat.sub_add_cancel hk]

private theorem middle (m : ℕ) :
    (m+1) * m.choose (m/2) ≤ 2 * ((m+1).sqrt+1) * 2^m := by
  have le : (m+4).sqrt ≤ (m+1).sqrt + 1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    nlinarith [Nat.lt_succ_sqrt (m+1)]
  have b := Nat.mul_le_mul_right (2^m) (show 5*((m+4).sqrt+1) ≤ 12*((m+1).sqrt+1) by omega)
  linarith only [central_bound m,b]

private theorem sum_error (pa : a ≤ C*(m+1)) (pw : w ≤ C*(m+1)) (ph : 2*h ≤ m+C) :
    2 * cut t a w m h ≤ total t a m +
      2^(t+1) * (64 * ((30+2*C) * ((C+1)*(m+1))^3 * m.choose (m/2))) := by
  have coeff : (∑ i ∈ range 4, Nat.choose 3 i * 3^i) = 64 := by decide
  unfold cut total
  rw [mul_left_comm, ← mul_add, ← coeff, mul_sum, sum_mul, ← sum_add_distrib]
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ 3 := by rw [mem_range] at hi; omega
  have u := Nat.mul_le_mul_left (Nat.choose 3 i * a^(3-i) * 3^i) (twice_upper w hi' ph)
  have v := Nat.mul_le_mul_left (Nat.choose 3 i * 3^i * (30+2*C) * m.choose (m/2))
    (product_bound pa pw hi')
  linarith only [u,v]

/-- An absolute constant for the window when the two spatial parameters
are at most C(m+1) and the ratio cutoff at most (m+C)/2. -/
def K (C : ℕ) : ℕ := 128 * (30+2*C) * (C+1)^3

/-- The excess of twice the truncated rank bound over the exact budget
has order at most 2^(t+m+1) times (m+1)^(5/2) for fixed C. -/
theorem window_le (pa : a ≤ C*(m+1)) (pw : w ≤ C*(m+1)) (ph : 2*h ≤ m+C) :
    2 * cut t a w m h ≤ total t a m + K C * 2^(t+m+1) * (m+1)^2 * ((m+1).sqrt+1) := by
  refine (sum_error pa pw ph).trans (Nat.add_le_add_left ?_ _)
  have hmid := Nat.mul_le_mul_left
    (2^(t+1) * 64 * (30+2*C) * (C+1)^3 * (m+1)^2) (middle m)
  unfold K
  rw [show t+m+1 = t+1+m by omega,pow_add (2 : ℕ) (t+1) m]
  linarith only [hmid]

end Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp
