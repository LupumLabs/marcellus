import Max.Hypotheses.PolyMax.Height.Dependence.Dimension

/-! # Degree and weight scales for low-degree rational maps

The coordinate degrees are at most six. A single auxiliary equation of
degree at most `d` contributes a factor `d` to the necessary side length.
The enclosing input box also controls the coefficient growth.
-/

namespace Max.Hypotheses.PolyMax.Height.Dependence.Simplex

set_option autoImplicit false

/-- Side of the output box for maps of coordinate degree at most six. -/
def side (m d : ℕ) := d * 24^m

/-- Total degree available after substitution and clearing denominators. -/
def level (m d : ℕ) := m * (6 * side m d)

variable {m d : ℕ}

theorem side_pos (hd : 0 < d) (m : ℕ) : 0 < side m d := Nat.mul_pos hd (Nat.pow_pos (by decide))

theorem layers_lt (hm : 0 < m) (hd : 0 < d) :
    d * (2^(m+m-1) * (6*side m d)^(m-1)) < side m d ^ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let a := side (k+1) d
  have pos : 0 < 24^k * a^k :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (side_pos hd _))
  calc
    _ = (2*d) * (24^k * a^k) := by
      rw [show k+1+(k+1)-1 = 2*k+1 by omega,pow_succ,pow_mul]
      change d * (4^k * 2 * (6*a)^k) = _
      rw [mul_pow,show (24:ℕ)^k = 4^k * 6^k from mul_pow 4 6 k]
      ring
    _ < (24*d) * (24^k * a^k) :=
      Nat.mul_lt_mul_of_pos_right (by omega) pos
    _ = _ := by
      change _ = a^(k+1)
      rw [pow_succ]
      dsimp [a,side]
      ring

private theorem level_le (hm : 0 < m) (large : 144 ≤ m*d+2) :
    level m d + 1 ≤ (m*d+2) * edge m d := by
  have h : 6 * 24^m ≤ edge m d := calc
    _ ≤ 6^m * 24^m := Nat.mul_le_mul_right _ (Nat.le_self_pow hm.ne' _)
    _ = 144^m := (mul_pow (6:ℕ) 24 m).symm
    _ ≤ _ := Nat.pow_le_pow_left large _
  have pos := edge_pos m d
  rw [level,side,show m*(6*(d*24^m)) = m*d*(6*24^m) by ring,add_mul]
  have := Nat.mul_le_mul_left (m*d) h
  omega

theorem rows_le (hm : 0 < m) (large : 144 ≤ m*d+2) :
    (level m d + 1)^m ≤ radius m d := by
  refine (Nat.pow_le_pow_left (level_le hm large) _).trans_eq ?_
  rw [radius,edge,← pow_succ',← pow_mul,Nat.mul_comm (m+1)]

/-- The enclosing box is itself sufficient for all coefficients. Take the
minimum with the original radius for monotone downstream estimates. -/
def width (m d : ℕ) := min (radius m d) ((level m d + 1)^m)

theorem width_le (m d : ℕ) : width m d ≤ radius m d := min_le_left ..

theorem width_pos (m d : ℕ) : 0 < width m d :=
  lt_min (radius_pos ..) (Nat.pow_pos (Nat.succ_pos _))

theorem rows_width (hm : 0 < m) (large : 144 ≤ m*d+2) :
    (level m d + 1)^m ≤ width m d := le_min (rows_le hm large) le_rfl

theorem columns_width (hm : 0 < m) (large : 144 ≤ m*d+2) :
    side m d ^ m ≤ width m d :=
  (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ (by omega : 0 < m*6)).trans
    (show m*6*side m d ≤ level m d+1 by rw [level,mul_assoc]; omega)) _).trans (rows_width hm large)

theorem degree_width (hm : 0 < m) (large : 144 ≤ m*d+2) :
    m * side m d ≤ width m d := by
  refine le_trans ?_ ((Nat.le_self_pow hm.ne' (level m d+1)).trans (rows_width hm large))
  rw [level,← mul_assoc,mul_right_comm m 6]
  omega

theorem columns_le (hm : 0 < m) (large : 144 ≤ m*d+2) :
    side m d ^ m ≤ radius m d :=
  (columns_width hm large).trans (width_le ..)

theorem degree_le (hm : 0 < m) (large : 144 ≤ m*d+2) :
    m * side m d ≤ radius m d :=
  (degree_width hm large).trans (width_le ..)

end Max.Hypotheses.PolyMax.Height.Dependence.Simplex
