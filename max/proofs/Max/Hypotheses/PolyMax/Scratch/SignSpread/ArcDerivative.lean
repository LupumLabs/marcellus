import Max.Hypotheses.PolyMax.Curve
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A linear test for the derivative of a radial charge demand

The derivative of a negative square root times a sum of inverse cubes
is a negative common factor times another linear sum, with
inverse fifth powers. The numerator degree is at most six times the
chart degree. There is no expansion over signs of square roots.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcDerivative

open Curve Polynomial Filter Topology Finset

set_option autoImplicit false
noncomputable section


variable {n d : ℕ} {P N B : ℝ[X]} {t : ℝ}

def row (P N B : ℝ[X]) :=
  (derivative P*N + 2*P*derivative N)*B - 3*P*N*derivative B

theorem degree (a : P.natDegree ≤ 2*d) (b : N.natDegree ≤ 2*d) (c : B.natDegree ≤ 2*d) :
    (row P N B).natDegree ≤ 6*d := by
  have u := natDegree_derivative_le P
  have v := natDegree_derivative_le N
  have w := natDegree_derivative_le B
  have two : (2*P).natDegree ≤ 2*d := by
    apply (natDegree_mul_le ..).trans
    simp
    exact a
  have three : (3*P).natDegree ≤ 2*d := by
    apply (natDegree_mul_le ..).trans
    simp
    exact a
  apply (natDegree_sub_le ..).trans
  refine max_le ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_)
  · have e := natDegree_add_le (derivative P*N) (2*P*derivative N)
    have f := natDegree_mul_le (p := derivative P) (q := N)
    have g := natDegree_mul_le (p := 2*P) (q := derivative N)
    omega
  have e := natDegree_mul_le (p := 3*P) (q := N)
  omega

def term (P N B : ℝ[X]) (t : ℝ) :=
  -Real.sqrt (P.eval t) * (N.eval t * B.eval t ^ (-(3:ℝ)/2))

theorem one (a : 0 < P.eval t) (b : 0 < B.eval t) :
    HasDerivAt (term P N B)
      ((-1/(2*Real.sqrt (P.eval t))) * ((row P N B).eval t * B.eval t ^ (-(5:ℝ)/2))) t := by
  have k := (B.hasDerivAt t).rpow_const (p := -(3:ℝ)/2) (Or.inl b.ne')
  have m := ((P.hasDerivAt t).sqrt a.ne').neg.mul ((N.hasDerivAt t).mul k)
  have e : B.eval t ^ (-(3:ℝ)/2) = B.eval t ^ (-(5:ℝ)/2) * B.eval t := by
    rw [← Real.rpow_add_one b.ne']
    norm_num
  have g : -Real.sqrt (P.eval t) =
      -1/(2*Real.sqrt (P.eval t)) * (2 * P.eval t) := by
    have r := Real.sqrt_pos.mpr a
    field_simp
    nlinarith [Real.sq_sqrt a.le]
  convert m using 1 <;> try rfl
  simp only [row,eval_sub,eval_add,eval_mul,eval_ofNat,Pi.neg_apply,Pi.mul_apply,
    show -(3:ℝ)/2-1 = -5/2 by norm_num,e,g]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcDerivative
