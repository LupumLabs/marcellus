import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTransfer

/-! # Cost of a rational approximation at fixed physical degree

The degree enters with exponent six, independently of n. For the
nearest-site construction there are six cones per site, two scalar
readings per site and six common readings. All exponents refer to
the number of real physical intersections counted with multiplicity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPrices

open Resolution JointTransfer

set_option autoImplicit false
noncomputable section

variable {n d k r : ℕ}

theorem graphs (hn : 0 < n) (d : ℕ) :
    HeightApolloniusCount.price (d+d+6) (n^3) ≤
      (1 + 60^3*2) * ((n+d)^3 * n^21) := by
  have lo : n^3 ≤ (n+d)^3 * n^21 :=
    (Nat.pow_le_pow_left (Nat.le_add_right ..) 3).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hi : (n^3)^3 + (n^3)^2 ≤ 2*(n^3)^3 := by
    rw [two_mul]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by positivity) (by decide)) _
  have c : 10*(d+d+6) ≤ 60*(n+d) := by omega
  unfold HeightApolloniusCount.price Curve.budget
  rw [zero_add,mul_one]
  refine (Nat.add_le_add lo (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c 3))
    hi)).trans_eq ?_
  ring

theorem critical (hn : 0 < n) (d : ℕ) :
    JointCritical.price n (d+d) ≤ 2^35 * n^21 * (n+d)^6 := by
  have c : 2*(6*(d+d)+2*(2*n)+2) ≤ 24*(n+d) := by omega
  unfold JointCritical.price HeightApolloniusBarrier.charge
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (graphs hn d)
    (Nat.pow_le_pow_left c 3))).trans ?_
  calc
    _ = 3*(1+60^3*2)*24^3 * n^21 * (n+d)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

theorem model (hn : 0 < n) (d k r : ℕ) :
    price n d k r ≤ 2^45 * k * (3+r)^2 * n^21 * (n+d)^6 := by
  unfold price
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (critical hn d)))).trans ?_
  calc
    _ = (36*16*2^35) * k * (3+r)^2 * n^21 * (n+d)^6 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem cones (hn : 0 < n) (d : ℕ) :
    price n d (6*n) (3+2*n) ≤ 2^54 * n^24 * (n+d)^6 := by
  have small : 3 + (3 + 2*n) ≤ 8*n := by omega
  refine (model hn d (6*n) (3+2*n)).trans ?_
  calc
    _ ≤ 2^45*(6*n)*(8*n)^2*n^21*(n+d)^6 := by gcongr
    _ = (2^45*6*8^2) * n^24 * (n+d)^6 := by ring
    _ ≤ _ := by gcongr; norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPrices
