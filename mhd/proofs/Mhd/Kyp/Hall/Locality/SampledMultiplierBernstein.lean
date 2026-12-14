import Mhd.Kyp.Hall.Locality.SampledInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Curvature of a cosine polynomial

Averaging at equal distances from an angle gives a polynomial in
the cosine of the offset. Its derivative at one is the negative
second derivative at the chosen angle. Chebyshev extremality at
one thus controls the curvature on the whole circle.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Set Polynomial Polynomial.Chebyshev

variable {f : ℝ → ℝ} {d : ℕ} {A : ℝ}

private theorem centered (hf : Harmonics d f) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ x, HasDerivAt f (g x) x) ∧
      ∀ x, ∃ p : ℝ[X], p.natDegree ≤ d ∧
        (∀ t, p.eval (cos t) = (f (x+t)+f (x-t))/2) ∧
        HasDerivAt g (-p.derivative.eval 1) x := by
  induction hf with
  | wave k hk =>
    refine ⟨fun x => -sin (k*x)*k,by simp,fun x => ?_,fun x => ?_⟩
    · simpa using ((hasDerivAt_id' x).const_mul (k:ℝ)).cos
    refine ⟨C (cos (k*x))*T ℝ k,(natDegree_C_mul_le _ _).trans
      (by simpa [natDegree_T] using hk),fun t => ?_,?_⟩
    · dsimp only
      rw [eval_mul,eval_C,T_real_cos,Int.cast_natCast,mul_add,mul_sub,cos_add,cos_sub]
      ring
    rw [derivative_C_mul,eval_mul,eval_C,derivative_T_eval_one,Int.cast_natCast]
    rw [show -(cos (k*x)*(k:ℝ)^2) = -(cos (k*x)*(k*1))*k by ring]
    exact ((hasDerivAt_id' x).const_mul (k:ℝ)).sin.neg.mul_const (k:ℝ)
  | add _ _ u v =>
    obtain ⟨g,hg,hg',hu⟩ := u
    obtain ⟨j,hj,hj',hv⟩ := v
    refine ⟨fun x => g x+j x,by simp [hg,hj],fun x => (hg' x).add (hj' x),fun x => ?_⟩
    obtain ⟨p,hp,he,ha⟩ := hu x
    obtain ⟨q,hq,he',hb⟩ := hv x
    refine ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),fun t => ?_,?_⟩
    · rw [eval_add,he,he']
      ring
    rw [map_add,eval_add,neg_add]
    exact ha.add hb
  | scale a _ u =>
    obtain ⟨g,hg,hg',hu⟩ := u
    refine ⟨fun x => a*g x,by simp [hg],fun x => (hg' x).const_mul a,fun x => ?_⟩
    obtain ⟨p,hp,he,ha⟩ := hu x
    refine ⟨C a*p,(natDegree_C_mul_le _ _).trans hp,fun t => ?_,?_⟩
    · rw [eval_mul,eval_C,he]
      ring
    rw [derivative_C_mul,eval_mul,eval_C,← mul_neg]
    exact ha.const_mul a

private theorem curvature (hf : Harmonics d f) (hA : 0 < A) (hb : ∀ t, |f t| ≤ A) :
    (∀ x, DifferentiableAt ℝ f x) ∧ deriv f 0 = 0 ∧
    ∀ x, DifferentiableAt ℝ (deriv f) x ∧ -((d:ℝ)^2*A) ≤ deriv (deriv f) x := by
  obtain ⟨g,hg,hg',hu⟩ := centered hf
  have he : deriv f = g := funext fun x => (hg' x).deriv
  rw [he]
  refine ⟨fun x => (hg' x).differentiableAt,hg,fun x => ?_⟩
  obtain ⟨p,hp,hp',hd⟩ := hu x
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,neg_le_neg_iff,← div_le_iff₀ hA,div_eq_inv_mul]
  have hh : (C A⁻¹*p).degree ≤ d :=
    degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hp)
  have hu' (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : |(C A⁻¹*p).eval y| ≤ 1 := by
    rw [eval_mul,eval_C,abs_mul,abs_of_pos (inv_pos.mpr hA),inv_mul_le_iff₀ hA,mul_one,
      ← cos_arccos hy.1 hy.2,hp',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((abs_add_le _ _).trans (by linarith only [hb (x+arccos y),hb (x-arccos y)]))
  have h := eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl hh hu'
  simpa only [Function.iterate_one,derivative_C_mul,eval_mul,eval_C,
    derivative_T_eval_one,Int.cast_natCast] using h

/-- Trigonometric Bernstein bound for the second derivative of an even polynomial. -/
theorem Harmonics.bernstein_second (hf : Harmonics d f) (hA : 0 < A)
    (hb : ∀ t, |f t| ≤ A) (x : ℝ) :
    |deriv (deriv f) x| ≤ (d:ℝ)^2*A := by
  have hn : Harmonics d (fun t => -f t) := by simpa using hf.scale (-1)
  have hu := (curvature hn hA (by simpa using hb)).2.2 x
  refine abs_le.mpr ⟨((curvature hf hA hb).2.2 x).2,?_⟩
  have he : deriv (-f) = -(deriv f) := deriv.neg'
  have h : -((d:ℝ)^2*A) ≤ deriv (deriv (-f)) x := hu.2
  rwa [he,deriv.neg,neg_le_neg_iff] at h

/-- The quadratic lower support at any stationary point. -/
theorem Harmonics.stationary_bound (hf : Harmonics d f) (hA : 0 < A)
    (hb : ∀ t, |f t| ≤ A) {x : ℝ} (hx : deriv f x = 0) (y : ℝ) :
    f x ≤ f y + (d:ℝ)^2*A/2*(y-x)^2 := by
  obtain ⟨hd,_,hh⟩ := curvature hf hA hb
  let C := (d:ℝ)^2*A
  let F t := f t + C/2*(t-x)^2
  let G t := deriv f t + C*(t-x)
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    have h := (((hasDerivAt_id' t).sub_const x).pow 2).const_mul (C/2)
    unfold G
    rw [show C*(t-x) = C/2*((2:ℕ)*(t-x)^(2-1)*1) by norm_num; ring]
    exact (hd t).hasDerivAt.add h
  have hG (t : ℝ) : HasDerivAt G (deriv (deriv f) t + C) t := by
    simpa only [mul_one] using! ((hh t).1.hasDerivAt.add
      (((hasDerivAt_id' t).sub_const x).const_mul C))
  have hc : ConvexOn ℝ univ F :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => (hG t).hasDerivWithinAt)
      (fun t _ => neg_le_iff_add_nonneg.mp (hh t).2)
  have hmin := hc.isMinOn_of_rightDeriv_eq_zero (x := x) (by simp)
    (by rw [(hF x).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)]; simp [G,hx])
  simpa only [F,C,sub_self,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,add_zero] using
    (show F x ≤ F y from hmin (mem_univ y))

theorem Harmonics.deriv_zero (hf : Harmonics d f) : deriv f 0 = 0 := by
  obtain ⟨_,hg,hg',_⟩ := centered hf
  exact (hg' 0).deriv.trans hg

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
