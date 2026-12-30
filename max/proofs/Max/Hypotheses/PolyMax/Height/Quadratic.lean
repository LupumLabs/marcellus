import Max.Hypotheses.PolyMax.Height.Quadratic.Grid
import Max.Hypotheses.PolyMax.Height.Size

/-! # Quadratic inner exponent for all signings

Both matrices have size at most `2^(120*n^2)`. The first uses only
the box enclosing the simplex and the second uses the interpolation
determinant. In particular the large discriminant degree enters only
to a power linear in the number of sites.
-/

namespace Max.Hypotheses.PolyMax.Height.Quadratic

open Size

set_option autoImplicit false

variable {n : ℕ}

private theorem base (hn : 0 < n) : (4*n+1)*D n + 1 ≤ 2^(30*n) := by
  have h : 0 < D n := by unfold D; positivity
  calc
    _ ≤ 8*n*D n := by nlinarith
    _ ≤ 2^3*2^n*2^(26*n) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) (degree_bound hn)
    _ = 2^(3+n+26*n) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem first (hn : 0 < n) :
    Dependence.Simplex.width (4*n) (10*n) ≤ 2^(120*n^2) := by
  have le : Dependence.Simplex.level (4*n) (10*n) ≤ 3 * D n := by
    rw [D,Dependence.Simplex.level]
    linarith [Nat.zero_le (2^n), Nat.zero_le (n*n)]
  have h : 3 * D n ≤ (4*n+1)*D n := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ (Dependence.Simplex.level (4*n) (10*n) + 1)^(4*n) := min_le_right ..
    _ ≤ (2^(30*n))^(4*n) :=
      Nat.pow_le_pow_left ((Nat.add_le_add_right (le.trans h) _).trans (base hn)) _
    _ = _ := by rw [← pow_mul]; congr 1; ring

private theorem second (hn : 0 < n) : width (4*n) (D n) ≤ 2^(120*n^2) := by
  refine (Nat.pow_le_pow_left (base hn) (4*n)).trans_eq ?_
  rw [← pow_mul]
  congr 1
  ring

private theorem factor (hn : 0 < n) : B n + D n + 3 ≤ 2^(250*n^2) := by
  let r := 2^(120*n^2)
  have up : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have square : n^2 ≤ r := calc
    _ ≤ 2^(n^2) := Nat.lt_two_pow_self.le
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have sign : n*2^n ≤ r := calc
    _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have deg : D n ≤ r := (degree_bound hn).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have cube : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
  have w : (64*n^3+8) * Dependence.Simplex.width (4*n) (10*n)^2 ≤ 72*n^3*r^2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (first hn) _)
  have rr : r ≤ r^2 := Nat.le_self_pow (by decide) r
  calc
    _ ≤ 72*n^3*r^2 + 11*r := by rw [B,← pow_two n]; omega
    _ ≤ 128*n^3*r^2 := by nlinarith [Nat.le_mul_of_pos_left (r^2) cube]
    _ ≤ 2^7*(2^n)^3*r^2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^(7+n*3+120*n^2*2) := by
      dsimp only [r]
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem grid_bound (m d b : ℕ) (hm : 0 < m) :
    denominator m d b ≤ 2^(4*cost m d b) := by
  let e := cost m d b
  have pos : 1 ≤ width m d := Nat.one_le_pow _ _ (by omega)
  have low : m*d ≤ width m d := calc
    _ ≤ (m+1)*d + 1 := by rw [add_mul]; omega
    _ ≤ _ := Nat.le_self_pow hm.ne' _
  have big : m*d ≤ e :=
    (low.trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have side : b+d+3 ≤ e := Nat.le_mul_of_pos_right _ (by positivity)
  change m*d*2^b*2^e + 1 ≤ 2^(4*e)
  calc
    _ ≤ 2^e * 2^e * 2^e + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (big.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by decide) (by omega)))) _
    _ ≤ 2^e * 2^e * 2^e * 2 := by
      have : 0 < 2^e * 2^e * 2^e := by positivity
      omega
    _ = 2^(e+e+e+1) := by rw [pow_succ,pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- A single denominator for the Maxwell chamber with every signing included. -/
theorem bound (hn : 0 < n) :
    denominator (4*n) (D n) (B n) ≤ 2^(2^(500*n^2)) := by
  refine (grid_bound _ _ _ (by omega)).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ ≤ 2^2 * (2^(250*n^2) * (2^(120*n^2))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (factor hn) (Nat.pow_le_pow_left (second hn) _))
    _ = 2^(2+(250*n^2+120*n^2*2)) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

end Max.Hypotheses.PolyMax.Height.Quadratic
