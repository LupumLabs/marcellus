import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeMoments
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTrace

/-! # A sign for the corrected fourth derivative

In units where the signed transverse mass is three, the
transverse field derivative in the source plane is −3.
Consequently the correction adds the square of the mixed
third moment. A zero forces every inverse radius to vanish.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeQuartic

open JointThreeBasis JointThreeProducts JointThreeMoments JointThreeTrace
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r W X Y b : Fin 3 → K} {ρ A B C D u v w : K}

def cubic (r b X Y : Fin 3 → K) :=
  6*pair r X (prod b X X) - 9*pair r Y (prod b X Y)

def mixed (r b X Y : Fin 3 → K) :=
  12*pair r Y (prod b X X) - 3*pair r Y (prod b Y Y)

def fourthLine (r b X Y : Fin 3 → K) :=
  -24*pair r (prod b X X) (prod b X X) + 72*pair r (prod b X Y) (prod b X Y) -
    9*pair r (prod b Y Y) (prod b Y Y)

def corrected (r b X Y : Fin 3 → K) := fourthLine r b X Y + mixed r b X Y ^ 2

theorem scalar {α : K}
    (rel : 2*α + A*C+B*D/2 = B^2+C^2/2)
    (var : (A+C/2)^2 ≤ 3*(2*α+A^2+B^2+C^2/4))
    (third : 6*A-9*C = 0)
    (low : -24*(α+A^2+B^2/2) + 72*(B^2+C^2/2) -
      9*(4*α+C^2+D^2/2) + (12*B-3*D)^2 ≤ 0) :
    α = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have eq : C = 2*A/3 := by linarith only [third]
  subst C
  have slack : 10*B^2 + (3*D-16*B)^2/2 ≤ 0 := by linarith only [low,var,rel]
  have bb : B^2 = 0 := by
    linarith only [slack,sq_nonneg B,sq_nonneg (3*D-16*B)]
  have b0 := sq_eq_zero_iff.mp bb
  have dd : (3*D-16*B)^2 = 0 := by
    linarith only [slack,sq_nonneg B,sq_nonneg (3*D-16*B)]
  have d0 : D = 0 := by linarith only [sq_eq_zero_iff.mp dd,b0]
  subst B D
  have a0 : A^2 = 0 := by linarith only [low,rel,sq_nonneg A]
  have ha := sq_eq_zero_iff.mp a0
  exact ⟨by linarith only [a0,rel],ha,rfl,by rw [ha]; ring,rfl⟩

theorem strict (h : Axes r W X Y) (scale : ∀ i, b i * W i = ρ)
    (unit : ∀ i, X i ^ 2+Y i ^ 2 = 1) (near : ∃ i, b i ≠ 0)
    (third : cubic r b X Y = 0) : 0 < corrected r b X Y := by
  obtain ⟨u,v,w,t⟩ := tables h scale
  obtain ⟨f,g,l⟩ := fourth h t
  by_contra! low
  rw [corrected,fourthLine,mixed,f,g,l] at low
  obtain ⟨eq,ha,hb,hc,hd⟩ := scalar (relation h t) (variance h t) third low
  obtain ⟨i,ne⟩ := near
  exact ne (horizon h t eq ha hb hc hd unit i)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeQuartic
