import Max.Heat.TreeBacktrackRounded

/-! # Finding the smallest rounded minimizer

First find the least positive d with h ≤ d(d+1)a. This minimizes the
unrounded expression and hence its ceiling. A second binary search
on [1,d] finds where the rounded cost first reaches that minimum. -/

namespace Max.TreeLies.Rounded

set_option autoImplicit false

variable {h a d j k : ℕ}

/-- After clearing the denominator, rounding adds less than one width. -/
private theorem cost_bounds (h a : ℕ) (dp : 0 < d) :
    h + d*a*d ≤ cost h a d * d ∧ cost h a d * d < h + d*a*d + d := by
  have lower := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self ((h+d-1)/d))
  rw [Nat.succ_mul] at lower
  have upper := Nat.div_mul_le_self (h+d-1) d
  unfold cost
  rw [Nat.add_mul]
  omega

/-- Comparing h/d + da and h/j + ja suffices even after taking ceilings. -/
private theorem round_le (dp : 0 < d) (jp : 0 < j)
    (le : (h + d*a*d)*j ≤ (h + j*a*j)*d) : cost h a d ≤ cost h a j := by
  by_contra! bad
  linarith only [le, Nat.mul_lt_mul_of_pos_right (cost_bounds h a dp).2 jp,
    Nat.mul_le_mul_right d (cost_bounds h a jp).1,
    Nat.mul_le_mul_right (d*j) (Nat.succ_le_of_lt bad)]

/-- Costs are nonincreasing up to the crossing, including all ties. -/
private theorem left (lo : (d-1)*d*a < h) (kp : 0 < k) (le : k ≤ j) (jd : j ≤ d) :
    cost h a j ≤ cost h a k := by
  obtain rfl | lt := le.eq_or_lt
  · exact le_rfl
  apply round_le (kp.trans lt) kp
  have below := Nat.mul_le_mul_right a (Nat.mul_le_mul (show k ≤ d-1 by omega) jd)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  linarith only [Nat.mul_le_mul_right r (below.trans lo.le)]

theorem crossing (hp : 0 < h) (ap : 0 < a) (dp : 0 < d)
    (lo : (d-1)*d*a < h) (hi : h ≤ d*(d+1)*a) : cost h a d = envelope h a := by
  apply le_antisymm _ (minimum h ap dp).1
  have wp : 0 < width h a := (budget.size h a hp ap).1
  by_cases le : width h a ≤ d
  · exact left lo wp le le_rfl
  apply round_le dp wp
  have above := Nat.mul_le_mul_right a (Nat.mul_le_mul_left d (show d+1 ≤ width h a by omega))
  obtain ⟨r, eq⟩ := Nat.exists_eq_add_of_le (show d ≤ width h a by omega)
  have bound := Nat.mul_le_mul_right r (hi.trans above)
  rw [eq] at bound ⊢
  linarith only [bound]

theorem before_crossing (hp : 0 < h) (ap : 0 < a) (dp : 0 < d)
    (lo : (d-1)*d*a < h) (hi : h ≤ d*(d+1)*a) (jp : 0 < j) (le : j ≤ d) :
    cost h a j ≤ cost h a d ↔ width h a ≤ j := by
  rw [crossing hp ap dp lo hi]
  exact ⟨(minimum h ap jp).2, fun wj => left lo (width_pos h a) wj le⟩

/-- The crossing is two, yet width one already has minimum rounded cost. -/
theorem crossing_tie :
    (2-1)*2*1 < 3 ∧ 3 ≤ 2*(2+1)*1 ∧ cost 3 1 2 = envelope 3 1 ∧ width 3 1 = 1 := by
  decide

end Max.TreeLies.Rounded
