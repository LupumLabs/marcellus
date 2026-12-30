import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGradient

/-! # Homogeneous evaluation of a pair of Bézout identities

The two extreme monomials suffice for a square list of transverse tests.
The endpoint z = 0 uses the padded top coefficients even when a leading
coefficient of the underlying polynomial vanishes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBinary

open Polynomial Finset BranchFormGradient

set_option autoImplicit false
noncomputable section

variable {k l : ℕ} {p q : Polynomial ℝ}

theorem axis (k : ℕ) (p : Polynomial ℝ) (y : ℝ) :
    binary k p y 0 = p.coeff k * y^k := by
  rw [binary,sum_eq_single k]
  · simp
  · intro i hi ne
    rw [zero_pow (by have := mem_range.mp hi; omega : k-i ≠ 0),mul_zero]
  simp

theorem affine (hp : p.natDegree ≤ k) (y : ℝ) {z : ℝ} (nz : z ≠ 0) :
    binary k p y z = p.eval (y/z) * z^k := by
  rw [binary,eval_eq_sum_range' (Nat.lt_succ_of_le hp),sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,mul_div_assoc,
    div_eq_mul_inv,← pow_sub₀ _ nz le]

theorem product (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ l) (y z : ℝ) :
    binary k p y z * binary l q y z = binary (k+l) (p*q) y z := by
  by_cases hz : z = 0
  · rw [hz,axis,axis,axis,coeff_mul_add_eq_of_natDegree_le hp hq,pow_add]
    ring
  rw [affine hp _ hz,affine hq _ hz,
    affine (natDegree_mul_le.trans (Nat.add_le_add hp hq)) _ hz,eval_mul,pow_add]
  ring

theorem add (k : ℕ) (p q : Polynomial ℝ) (y z : ℝ) :
    binary k p y z + binary k q y z = binary k (p+q) y z := by
  simp only [binary,coeff_add,add_mul,sum_add_distrib]

theorem pure {j : ℕ} (hj : j ≤ k) (y z : ℝ) :
    binary k (X^j) y z = y^j * z^(k-j) := by
  rw [binary,sum_eq_single j]
  · rw [coeff_X_pow_self,one_mul]
  · intro i _ ne
    simp [coeff_X_pow,ne]
  simp [hj]

theorem evaluate {j : ℕ} {s t : Polynomial ℝ} (hj : j ≤ k+l)
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (hs : s.natDegree ≤ l) (ht : t.natDegree ≤ l)
    (eq : p*s + q*t = X^j) (y z : ℝ) :
    binary k p y z * binary l s y z + binary k q y z * binary l t y z =
      y^j * z^(k+l-j) := by
  rw [product hp hs,product hq ht,add,eq,pure hj]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetBinary
