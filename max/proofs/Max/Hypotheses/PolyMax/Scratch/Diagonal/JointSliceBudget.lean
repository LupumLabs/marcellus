import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceChange

/-! # Cubic site cost and ninth power of precision

Three spatial variables per chart give a seventh power for overlaps
and a third power for the labels. The polynomial clock with at least
half as many passes as precision bits saves one power in the product.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceBudget

open JointSliceNetwork

set_option autoImplicit false

def factor (M C : ℕ) := 4 * (2*(M*C^4 + M^2*(4*C+10)^7)+1) * M*C^3

theorem pay {M C m n D b v t k : ℕ} (hn : 0 < n) (hv : 0 < v) (sites : m ≤ M*n)
    (deg : D ≤ C*v) (low : b ≤ v) (enough : v ≤ 2*b)
    (charge : b*t ≤ (2*events m 3 D + b) * (m*D^3*(k+k))) :
    t ≤ factor M C * n^3 * v^9 * k := by
  let A := M*C^4 + M^2*(4*C+10)^7
  have sq : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have ev : events m 3 D ≤ A * n^2 * v^7 := by
    unfold events A
    rw [add_mul,add_mul]
    refine Nat.add_le_add ?_ ?_
    · calc
        _ ≤ M*n * (C*v)^4 := by gcongr
        _ = M*C^4 * n * v^4 := by ring
        _ ≤ _ := by gcongr; norm_num
    calc
      _ ≤ (M*n)^2 * ((4*C+10)*v)^7 := by
        gcongr
        rw [add_mul, mul_assoc]
        omega
      _ = _ := by ring
  have rest : b ≤ n^2*v^7 :=
    low.trans ((Nat.le_self_pow (by decide : 7 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  have total : 2 * events m 3 D + b ≤ (2*A+1)*n^2*v^7 := by
    calc
      _ ≤ 2*(A*n^2*v^7) + n^2*v^7 := by gcongr
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
  refine charge.trans ?_
  calc
    _ ≤ (2*A+1)*n^2*v^7 * (M*n*(C*v)^3*(k+k)) := by gcongr
    _ = v * (2*(2*A+1)*M*C^3 * n^3 * v^9 * k) := by ring
    _ ≤ 2*b * (2*(2*A+1)*M*C^3 * n^3 * v^9 * k) := Nat.mul_le_mul_right _ enough
    _ = _ := by unfold factor A; ring

end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceBudget
