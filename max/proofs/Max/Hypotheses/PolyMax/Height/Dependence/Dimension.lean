import Max.Hypotheses.PolyMax.Height.Dependence.Basic
import Mathlib.Tactic.Ring

/-! # Dimensions of the exponent boxes

Use the same output box for ordinary dependence and for dependence
modulo one equation. In the second case, shifts of the equation occupy
a full inner box. Its complement costs at most one face per variable
times the degree of the equation.
-/

namespace Max.Hypotheses.PolyMax.Height.Dependence

set_option autoImplicit false

/-- Side length of the output monomial box. -/
def edge (m d : ℕ) := (m*d+2)^m

/-- Side length after substitution and denominator clearing. -/
def width (m d : ℕ) := m*d*edge m d + 1

variable {m r d : ℕ}

theorem edge_pos (m d : ℕ) : 0 < edge m d := Nat.pow_pos (by omega)

theorem radius_pos (m d : ℕ) : 0 < radius m d := Nat.pow_pos (by omega)

private theorem radius_eq (m d : ℕ) :
    radius m d = ((m*d+2) * edge m d)^m := by
  rw [radius,edge,← pow_succ',← pow_mul,Nat.mul_comm (m+1)]

private theorem width_le (m d : ℕ) :
    width m d ≤ (m*d+2) * edge m d := by
  have := edge_pos m d
  rw [width,add_mul]
  omega

theorem d_le_width (hm : 0 < m) (d : ℕ) : d ≤ width m d :=
  (Nat.le_mul_of_pos_left d hm).trans ((Nat.le_mul_of_pos_right _ (edge_pos m d)).trans
    (Nat.le_succ _))

theorem times_edge_le (hm : 0 < m) (d : ℕ) : m * edge m d ≤ radius m d := by
  have h : m ≤ edge m d := (Nat.lt_pow_self (by omega : 1 < m*d+2)).le
  rw [radius_eq,mul_pow]
  exact Nat.mul_le_mul h (Nat.le_self_pow hm.ne' _)

theorem rows_le (le : r ≤ m) (d : ℕ) : width m d ^ r ≤ radius m d := by
  rw [radius_eq]
  exact (Nat.pow_le_pow_right (Nat.succ_pos _) le).trans (Nat.pow_le_pow_left (width_le m d) _)

theorem columns_le (m d : ℕ) : edge m d ^ m ≤ radius m d := by
  rw [radius_eq]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _

private theorem face_lt {k : ℕ} (km : m = k+1) (d : ℕ) :
    (m*d+1) * width m d ^ k < edge m d ^ m := by
  calc
    _ ≤ (m*d+1) * ((m*d+2) * edge m d)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le m d) k)
    _ < (m*d+2) * ((m*d+2) * edge m d)^k :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (Nat.mul_pos (by omega) (edge_pos _ _)))
    _ = _ := by
      rw [mul_pow,← mul_assoc,← pow_succ',← km]
      exact (pow_succ' (edge m d) k).symm.trans (congrArg (edge m d ^ ·) km.symm)

theorem more (lt : r < m) (d : ℕ) : width m d ^ r < edge m d ^ m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt lt)
  exact ((Nat.pow_le_pow_right (Nat.succ_pos _) (show r ≤ k by omega)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans_lt (face_lt hk d)

private theorem boundary (x d k : ℕ) :
    (x+d)^(k+1) ≤ x^(k+1) + (k+1)*d*(x+d)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (x+d)^(k+1)*x + (x+d)^(k+1)*d := by ring
      _ ≤ (x^(k+1) + (k+1)*d*(x+d)^k)*x + (x+d)^(k+1)*d :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ ≤ x^(k+1)*x + (k+1)*d*(x+d)^k*(x+d) + (x+d)^(k+1)*d := by
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _) _
      _ = _ := by ring

theorem more_mod (hm : 0 < m) (d : ℕ) :
    width m d ^ m < edge m d ^ m + (width m d - d)^m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := boundary (width m d - d) d k
  rw [Nat.sub_add_cancel (d_le_width hm _),← show m = k+1 from hk,add_comm] at h
  apply h.trans_lt
  exact Nat.add_lt_add_right ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt (face_lt hk d)) _

end Max.Hypotheses.PolyMax.Height.Dependence
