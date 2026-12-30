import Max.Hypotheses.PolyMax.Projective.Level.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor

/-! # Inverting a polynomial about a real pole -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Polynomial

set_option autoImplicit false
noncomputable section

variable {v z : ℝ} {Q : ℝ[X]}

/-- The inversion `z ^ d * Q (v + 1/z) / Q v` of a polynomial of degree d about the pole v. -/
def transfer (v : ℝ) (Q : ℝ[X]) : ℝ[X] :=
  C (Q.eval v)⁻¹ * (taylor v Q).reverse

private theorem trailing (hv : Q.eval v ≠ 0) : (taylor v Q).natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [taylor_coeff_zero]))

theorem transfer_monic (hv : Q.eval v ≠ 0) : (transfer v Q).Monic := by
  rw [Monic,transfer,leadingCoeff_mul,leadingCoeff_C,reverse_leadingCoeff,trailingCoeff,
    trailing hv,taylor_coeff_zero,inv_mul_cancel₀ hv]

theorem transfer_natDegree (hv : Q.eval v ≠ 0) : (transfer v Q).natDegree = Q.natDegree := by
  rw [transfer,natDegree_C_mul (inv_ne_zero hv),reverse_natDegree,trailing hv,natDegree_taylor,
    Nat.sub_zero]

theorem transfer_eval_zero (v : ℝ) (Q : ℝ[X]) :
    (transfer v Q).eval 0 = (Q.eval v)⁻¹ * Q.leadingCoeff := by
  rw [← coeff_zero_eq_eval_zero,transfer,coeff_C_mul,coeff_zero_reverse,leadingCoeff_taylor]

/-- Away from zero the inversion is the reflected value of the polynomial. -/
theorem transfer_eval (v : ℝ) (Q : ℝ[X]) (hz : z ≠ 0) :
    (transfer v Q).eval z = (Q.eval v)⁻¹ * (z ^ Q.natDegree * Q.eval (z⁻¹ + v)) := by
  haveI := invertibleOfNonzero (inv_ne_zero hz)
  have h : (taylor v Q).reverse.eval (⅟z⁻¹) * z⁻¹ ^ (taylor v Q).natDegree =
      (taylor v Q).eval z⁻¹ := eval₂_reverse_mul_pow (RingHom.id ℝ) z⁻¹ (taylor v Q)
  rw [invOf_eq_inv,inv_inv,natDegree_taylor,taylor_eval] at h
  rw [transfer,eval_mul,eval_C,← h,inv_pow]
  field_simp

/-- Inversion keeps a monic polynomial of even degree positive on the real line. -/
theorem transfer_pos (monic : Q.Monic) (even : Even Q.natDegree) (pos : ∀ x, 0 < Q.eval x)
    (v z : ℝ) : 0 < (transfer v Q).eval z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [transfer_eval_zero,monic.leadingCoeff,mul_one]
    exact inv_pos.mpr (pos v)
  · rw [transfer_eval v Q hz]
    exact mul_pos (inv_pos.mpr (pos v)) (mul_pos (even.pow_pos hz) (pos _))

/-- Inversion is injective on monic polynomials that do not vanish at the pole. -/
theorem transfer_injOn (v : ℝ) : Set.InjOn (transfer v) {Q | Q.Monic ∧ Q.eval v ≠ 0} := by
  rintro P ⟨mp,hp⟩ Q ⟨mq,hq⟩ h
  have deg : P.natDegree = Q.natDegree := by
    rw [← transfer_natDegree hp,← transfer_natDegree hq,h]
  have val := congrArg (eval 0) h
  rw [transfer_eval_zero,transfer_eval_zero,mp.leadingCoeff,mq.leadingCoeff,mul_one,mul_one,
    inv_inj] at val
  rw [transfer,transfer,val] at h
  have rev := mul_left_cancel₀ (C_ne_zero.mpr (inv_ne_zero hq)) h
  rw [reverse,reverse,natDegree_taylor,natDegree_taylor,deg] at rev
  exact taylor_injective v (by simpa using congrArg (reflect Q.natDegree) rev)

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
