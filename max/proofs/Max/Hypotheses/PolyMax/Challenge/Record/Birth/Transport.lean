import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Basic

/-! # Transporting pair inequalities through the change of scale

The two nearby displacements are divided by r. Instead of sending
the remaining sites to infinity, retain their displacements and
multiply their charges by |r|³. This gives the same common factor
on every mass and every summand of the Jacobian.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record.Birth

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p a : Fin n → Space} {q b : Fin n → ℝ} {x z : Space}
    {i j : Fin n} {r δ : ℝ}

def Rescaled (p : Fin n → Space) (q : Fin n → ℝ) (x : Space)
    (a : Fin n → Space) (b : Fin n → ℝ) (z : Space) (r : ℝ) (k : Fin n) : Prop :=
  (x - p k = r • (z - a k) ∧ b k = q k) ∨
  (x - p k = z - a k ∧ b k = |r|^3 * q k)

private theorem mass_eq (hr : r ≠ 0) {k : Fin n}
    (h : Rescaled p q x a b z r k) :
    mass a b z k = |r|^3 * mass p q x k := by
  unfold mass
  rcases h with ⟨d,u⟩ | ⟨d,u⟩
  · rw [d,u,norm_smul,Real.norm_eq_abs,mul_pow]
    field_simp
  · rw [d,u,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |r|^3), mul_div_assoc]

private theorem jac_eq (hr : r ≠ 0) (h : ∀ k, Rescaled p q x a b z r k) :
    jacobian a b z = |r|^3 • jacobian p q x := by
  ext v : 1
  rw [smul_apply, jacobian_apply, jacobian_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_sub (|r|^3)]
  simp only [dist_eq_norm, smul_smul]
  rcases h k with ⟨d,u⟩ | ⟨d,u⟩
  · rw [d,u,norm_smul,Real.norm_eq_abs,real_inner_smul_left, smul_smul]
    congr 2
    · rw [mul_pow]
      field_simp
    · rw [mul_pow, show |r|^5 = |r|^3 * r^2 by rw [← sq_abs r, ← pow_add]]
      field_simp
  · rw [d,u]
    congr 2 <;> ring

private theorem pull (hr : r ≠ 0) (h : ∀ k, Rescaled p q x a b z r k)
    (di : x - p i = r • (z - a i)) (dj : x - p j = r • (z - a j))
    (link : Link δ a b z i j) : Link δ p q x i j := by
  have pos := pow_pos (abs_pos.mpr hr) 3
  have m (k) := mass_eq hr (h k)
  constructor
  · have u := link.close
    rw [m, m, mul_left_comm] at u
    exact lt_of_mul_lt_mul_left u pos.le
  · rw [axis,di,dj,norm_smul,norm_smul,Real.norm_eq_abs,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,abs_mul,
      abs_inv,abs_mul,abs_abs,abs_norm, mul_inv_rev]
    have u := link.aligned
    rw [axis,real_inner_smul_left,abs_mul,abs_inv,abs_norm] at u
    convert! mul_lt_mul_of_pos_left u (abs_pos.mpr hr) using 1
    · ring
    · field_simp
  · intro k ki kj
    have u := link.small k ki kj
    rw [m, m, mul_left_comm, mul_left_comm δ] at u
    exact lt_of_mul_lt_mul_left u pos.le
  · have u := link.weak
    rw [jac_eq hr h, norm_smul, Real.norm_of_nonneg pos.le, m, mul_left_comm δ] at u
    exact lt_of_mul_lt_mul_left u pos.le

theorem transfer (hr : r ≠ 0) (h : ∀ k, Rescaled p q x a b z r k)
    (di : x - p i = r • (z - a i)) (dj : x - p j = r • (z - a j))
    (bi : b i = q i) (bj : b j = q j)
    (pair : Pair δ a b z i j) : Pair δ p q x i j :=
  ⟨by rw [← bi, ← bj]; exact pair.opposite, pull hr h di dj pair.left, pull hr h dj di pair.right⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record.Birth
