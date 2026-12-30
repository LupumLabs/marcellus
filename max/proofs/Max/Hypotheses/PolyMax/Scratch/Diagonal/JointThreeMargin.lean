import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeQuartic

/-! # A pointwise margin for the exact corrected quartic

For each of the three labels the corrected derivative, in
the normalization of JointThreeQuartic, pays one third of
the square of its inverse radius. No lower bound on the
angle between source rays occurs in the estimate.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeMargin

open JointThreeBasis JointThreeProducts JointThreeMoments JointThreeTrace JointThreeQuartic
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r W X Y b : Fin 3 → K} {ρ A B C D u v w : K}

theorem scalar {α Q : K}
    (rel : 2*α + A*C+B*D/2 = B^2+C^2/2)
    (var : (A+C/2)^2 ≤ 3*(2*α+A^2+B^2+C^2/4)) (third : 6*A-9*C = 0)
    (eq : Q = -24*(α+A^2+B^2/2) + 72*(B^2+C^2/2) -
      9*(4*α+C^2+D^2/2) + (12*B-3*D)^2) :
    6*α + (A+C)^2 + ((B+D)/2)^2 ≤ 3*Q := by
  have c : C = 2*A/3 := by linarith only [third]
  subst C
  have slack : 0 ≤ 2*A^2/9+6*B^2-3*B*D/2 := by linarith only [rel,var]
  have form : Q = 4*A^2/3 + 174*B^2 - 57*B*D + 9*D^2/2 := by
    linarith only [eq,rel]
  linarith only [form,rel,slack,sq_nonneg A,sq_nonneg B,sq_nonneg (53*D-310*B)]

theorem radius (h : Axes r W X Y) (t : Table W X Y b ρ A B C D u v w)
    (unit : ∀ i, X i ^ 2+Y i ^ 2 = 1) (i : Fin 3) :
    (b i)^2 ≤ 6*(u*ρ) + (A+C)^2 + ((B+D)/2)^2 := by
  have f := t.first i
  have l := t.last i
  unfold prod at f l
  have total : (b i)^2 = 3*(u*ρ)+b i*((A+C)*X i+(B+D)/2*Y i) := by
    linear_combination b i*f + b i*l - (b i)^2*unit i + (u+w)*t.scale i + (constants h t).2
  linarith only [total,congrArg ((b i)^2 * ·) (unit i),
    sq_nonneg (b i*X i-(A+C)),sq_nonneg (b i*Y i-(B+D)/2)]

theorem cost (h : Axes r W X Y) (scale : ∀ i, b i * W i = ρ)
    (unit : ∀ i, X i ^ 2+Y i ^ 2 = 1) (third : cubic r b X Y = 0) (i : Fin 3) :
    (b i)^2 ≤ 3*corrected r b X Y := by
  obtain ⟨u,v,w,t⟩ := tables h scale
  obtain ⟨f,g,l⟩ := fourth h t
  refine (radius h t unit i).trans (scalar (relation h t) (variance h t) third ?_)
  rw [corrected,fourthLine,mixed,f,g,l]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeMargin
