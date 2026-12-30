import Mathlib.Data.Real.Basic
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Resultant

/-! # Eliminating a noncollinear displacement -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

/-- The normalized projection equations on one side of a ratio chart. -/
structure Input (a b c d h u k : ℝ) : Prop where
  distinct : u-k ≠ 0
  positive : c-d-2*(a-b)*k+k^2 ≠ 0
  ratio : c-d-2*(a-b)*k+k^2 = h*(c-d-2*(a-b)*u+u^2)
  left : 3*(u-k)*(c-a*k) = u*(c-d-2*(a-b)*k+k^2)
  right : 3*(u-k)*(d-b*u) = k*(c-d-2*(a-b)*u+u^2)

variable {a b c d h u k : ℝ}

theorem Input.reduce (z : Input a b c d h u k) :
    (sys a b c d h).quad k = 0 ∧ (sys a b c d h).quartic k = 0 := by
  let N (r : ℝ) := c-d-2*(a-b)*r+r^2
  let D := 2*c+d-(a+2*b)*k-k^2
  have L : u * D = 3*k*(c-a*k) := by
    unfold D
    linear_combination z.left
  have U : (u-k)*D = k*N k := by
    unfold D N
    linear_combination z.left
  have T : 3*N k*(d-b*u) = D*N u := by
    apply mul_left_cancel₀ z.distinct
    linear_combination (N k) * z.right - (N u) * U
  rw [sys_quad,sys_quartic]
  constructor
  · apply mul_left_cancel₀ z.positive
    have eq : 3*N k*(d*D-b*(u*D)) = D^2*N u := by
      linear_combination D*T
    rw [L] at eq
    have sq : D^2*N u = (c-d)*D^2 - 2*(a-b)*D*(3*k*(c-a*k)) + (3*k*(c-a*k))^2 := by
      rw [← L]
      unfold N
      ring
    rw [sq] at eq
    unfold N D at eq
    linear_combination eq
  · have E : 3*h*(d-b*u) = D := by
      apply mul_left_cancel₀ z.positive
      change N k * _ = N k * _
      have ratio : N k = h*N u := z.ratio
      linear_combination h*T - D * ratio
    change D^2 - 3*h*(d*D-3*b*k*(c-a*k)) = 0
    linear_combination -D * E - 3*h*b * L

theorem origin (p q s a b : ℝ) :
    (eliminant p q s a b 0).E = -1296*p^6*(p-a^2)^2*(3*a^2+p)^3 := by
  have eq : chart p q s a b 0 =
      ⟨-3*a^2-p,8*a*p,-4*p^2,2*a,a^2-4*p,-4*a*p,4*p^2⟩ := by
    simp only [chart,sys,zero_mul,mul_zero,add_zero,sub_zero]
    congr 1 <;> ring
  rw [eliminant,eq]
  simp only [System.row]
  ring

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
