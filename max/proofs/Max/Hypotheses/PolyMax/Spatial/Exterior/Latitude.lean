import Max.Hypotheses.PolyMax.Spatial.Exterior.Transport

/-! # A nonsingular formula for exterior latitude moments

Multiply the signed rule by the squared distance D to the target.
The new latitude functional is a constant times the pushforward of
length on [−1,1] by g(u) = u + r(1−u²)/2. Since D(g) = (g')², the
transport equation becomes the derivative of g' times the pulled-back
test. The formula holds even when g reverses direction.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Electrostatics SpherePolynomial Finset Polynomial
open RepresentedKernel.Latitude.Circle
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def distancePoly (r : ℝ) : ℝ[X] := C (1+r^2) - C (2*r) * X

def bend (r t : ℝ) := t + (r/2) * (1 - t^2)

@[fun_prop] theorem continuous_bend (r : ℝ) : Continuous (bend r) := by
  unfold bend
  fun_prop

private theorem derivative_bend (r t : ℝ) : HasDerivAt (bend r) (1-r*t) t := by
  convert! (hasDerivAt_id' t).fun_add (((hasDerivAt_pow 2 t).const_sub 1).const_mul (r/2))
    using 1
  norm_num
  ring

private def shift (r : ℝ) (p : ℝ[X]) := distancePoly r * derivative p - C r * p

private def length (r : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in (-1:ℝ)..1, p.eval (bend r t)
  map_add' p q := by
    simp only [eval_add]
    apply intervalIntegral.integral_add
    · exact (p.continuous.comp (continuous_bend r)).intervalIntegrable _ _
    · exact (q.continuous.comp (continuous_bend r)).intervalIntegrable _ _
  map_smul' b p := by simp [intervalIntegral.integral_const_mul]

private theorem shift_length (r : ℝ) (p : ℝ[X]) :
    length r (shift r p) = (1-r)*p.eval 1 - (1+r)*p.eval (-1) := by
  let F := fun t => (1 - r*t) * p.eval (bend r t)
  have hd (t : ℝ) : HasDerivAt F ((shift r p).eval (bend r t)) t := by
    have H := ((hasDerivAt_id' t).const_mul r).const_sub 1
    convert! H.fun_mul ((p.hasDerivAt _).comp t (derivative_bend r t)) using 1
    simp only [shift, distancePoly, eval_sub, eval_mul, eval_C, eval_X, bend, Function.comp_apply]
    ring
  change (∫ t in (-1:ℝ)..1, (shift r p).eval (bend r t)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ => hd t)
    (((shift r p).continuous.comp (continuous_bend r)).intervalIntegrable _ _)]
  simp [F, bend]

private theorem shift_unique {d : ℕ} {r : ℝ} (hr : 0 < r) {L : ℝ[X] →ₗ[ℝ] ℝ}
    (vanish : ∀ p : ℝ[X], p.natDegree < d → L (shift r p) = 0)
    {p : ℝ[X]} (hp : p.natDegree < d) : L p = 0 := by
  have mono (k : ℕ) (hk : k < d) : L (X ^ k) = 0 := by
    have eq := vanish (X ^ k) (by simpa using hk)
    induction k with
    | zero =>
      rw [pow_zero, shift, derivative_one, mul_zero, zero_sub, map_neg, ← smul_eq_C_mul,
        map_smul, smul_eq_mul] at eq
      rw [pow_zero]
      exact (mul_eq_zero.mp (neg_eq_zero.mp eq)).resolve_left hr.ne'
    | succ k ih =>
      have low := ih (by omega) (vanish _ (by simpa using (show k < d by omega)))
      have e : shift r (X ^ (k+1)) = C ((1+r^2)*((k:ℝ)+1)) * X^k -
          C (((k:ℝ)*2+3)*r) * X^(k+1) := by
        rw [shift, derivative_X_pow]
        simp only [distancePoly, Nat.add_sub_cancel, Nat.cast_succ,
          map_add, map_mul, map_one, map_ofNat, map_pow, pow_succ]
        ring
      rw [e, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, low, mul_zero, zero_sub] at eq
      exact (mul_eq_zero.mp (neg_eq_zero.mp eq)).resolve_left (by positivity)
  rw [as_sum_range_C_mul_X_pow p, map_sum]
  apply sum_eq_zero
  intro i hi
  rw [← smul_eq_C_mul, map_smul, mono i (by have := mem_range.mp hi; omega), smul_zero]

variable {d : ℕ} {a : Space} {r m : ℝ} {F : ℝ[X] →ₗ[ℝ] ℝ}

theorem Axial.bend_formula (ha : ‖a‖ = 1) (hr : 0 < r) (h : Axial a d r m F)
    (p : ℝ[X]) (hp : p.natDegree < d) :
    F (distancePoly r * p) =
      m * (1-r^2) * (∫ t in (-1:ℝ)..1, p.eval (bend r t)) := by
  let L := F.comp (LinearMap.mulLeft ℝ (distancePoly r)) - (m * (1-r^2)) • length r
  suffices L p = 0 from sub_eq_zero.mp this
  apply shift_unique hr _ hp
  intro q hq
  have deg : (distancePoly r * q).natDegree ≤ d := by
    have le : (distancePoly r).natDegree ≤ 1 := by
      unfold distancePoly
      exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_mul_le.trans (by omega)
  have e : Legendre.transport r (distancePoly r * q) = distancePoly r * shift r q := by
    simp only [Legendre.transport, shift, distancePoly, derivative_mul, map_sub, derivative_C,
      derivative_X, mul_one, zero_mul, zero_add]
    rw [map_mul C, map_ofNat]
    ring
  change F (distancePoly r * shift r q) - m * (1-r^2) * length r (shift r q) = 0
  rw [← e, h.transport ha _ deg, shift_length]
  simp only [eval_mul, distancePoly, eval_sub, eval_C, eval_X]
  ring

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
