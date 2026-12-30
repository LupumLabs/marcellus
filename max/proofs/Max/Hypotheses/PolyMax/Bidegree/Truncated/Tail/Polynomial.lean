import Max.Hypotheses.PolyMax.Bidegree.Truncated.Tail.Central
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Tail.Half
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-! # Cubic term and boundary terms of the truncated count -/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

set_option autoImplicit false

private theorem choose_three (r : ℕ) :
    6 * (r+3).choose 3 = (r+3) * (r+2) * (r+1) := by
  have a := Nat.add_one_mul_choose_eq (r+2) 2
  have b := Nat.add_one_mul_choose_eq (r+1) 1
  rw [Nat.choose_one_right] at b
  change (r+3) * (r+2).choose 2 = (r+3).choose 3 * 3 at a
  change (r+2) * (r+1) = (r+2).choose 2 * 2 at b
  rw [mul_assoc,b]
  linarith

private theorem middle (r : ℕ) :
    32 * 27 * (r+3).choose 3 * partialSum r ((r+27)/2) ≤
      2^(r+3) * (9*(r+4)^3 + 210*(r+4)^2*((r+4).sqrt+1)) := by
  calc
    _ = 72 * (6 * (r+3).choose 3) * (2 * partialSum r ((r+27)/2)) := by ring
    _ ≤ 72 * ((r+3)*(r+2)*(r+1)) * (2^r + 28 * r.choose (r/2)) := by
      rw [choose_three]
      exact Nat.mul_le_mul_left _ (partialSum_half r)
    _ = 72 * (r+3) * (r+2) * (r+1) * 2^r +
          336 * (r+3) * (r+2) * (6 * (r+1) * r.choose (r/2)) := by ring
    _ ≤ 72 * (r+4) * (r+4) * (r+4) * 2^r +
          336 * (r+4) * (r+4) * (5 * ((r+4).sqrt+1) * 2^r) := by
      have h := central_bound r
      apply Nat.add_le_add
      · gcongr <;> omega
      exact Nat.mul_le_mul (by gcongr <;> omega) h
    _ = _ := by rw [pow_add]; ring

theorem main_term (m : ℕ) :
    32 * 27 * m.choose 3 * partialSum (m-3) ((m+24)/2) ≤
      2^m * (9*(m+1)^3 + 210*(m+1)^2*((m+1).sqrt+1)) := by
  rcases lt_or_ge m 3 with lt|le
  · rw [Nat.choose_eq_zero_of_lt lt,mul_zero,zero_mul]
    exact Nat.zero_le _
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [Nat.add_sub_cancel,Nat.add_assoc r 3 24]
  exact middle r

private theorem binary_le (m k h : ℕ) : binary m k h ≤ (m+7).choose k * 2^m := by
  have le := (partialSum_le (m-k) h).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le m k))
  have top := Nat.choose_le_choose k (show m ≤ m+7 by omega)
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _).trans
  rw [← add_mul,Nat.add_sub_of_le top]

private theorem lower (m : ℕ) :
    (m+7).choose 0 + 9*(m+7).choose 1 + 27*(m+7).choose 2 +
      27*((m+7).choose 3 - m.choose 3) = 108*(m+1)^2 + 441*(m+1) + 1027 := by
  have a : 2 * (m+7).choose 2 = (m+7)*(m+6) := by
    have eq := Nat.add_one_mul_choose_eq (m+6) 1
    rw [Nat.choose_one_right] at eq
    exact (Nat.mul_comm _ _).trans eq.symm
  have b : 6 * m.choose 3 + 3*m^2 = m^3 + 2*m := by
    rcases lt_or_ge m 3 with lt|le
    · interval_cases m <;> decide
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [choose_three]
    ring
  have c := choose_three (m+4)
  have lt := Nat.choose_le_choose 3 (show m ≤ m+7 by omega)
  rw [Nat.choose_zero_right,Nat.choose_one_right]
  have h := Nat.sub_add_cancel lt
  change 6 * (m+7).choose 3 = (m+7)*(m+6)*(m+5) at c
  linarith

theorem split_cost (m h : ℕ) :
    cut m h ≤ 2 * (27 * m.choose 3 * partialSum (m-3) h +
      (108*(m+1)^2 + 441*(m+1) + 1027) * 2^m) := by
  unfold cut
  apply Nat.mul_le_mul_left
  rw [← lower]
  have a := binary_le m 0 h
  have b := binary_le m 1 h
  have c := binary_le m 2 h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show Nat.choose 3 0 = 1 by decide,show Nat.choose 3 1 = 3 by decide,
    show Nat.choose 3 2 = 3 by decide,show Nat.choose 3 3 = 1 by decide,
    show binary m 3 h = m.choose 3 * partialSum (m-3) h +
      ((m+7).choose 3 - m.choose 3) * 2^m by rfl]
  linarith

end Max.Hypotheses.PolyMax.Bidegree.Truncated
