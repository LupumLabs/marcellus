import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeProducts

/-! # Fourth moments from the signed product rules

One mixed fourth moment has two readings. Equating them
fixes the coefficient α without a choice of total mass.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeMoments

open Matrix JointThreeBasis JointThreeProducts
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
  {r W X Y b : Fin 3 → K} {ρ A B C D u v w : K}

variable (h : Axes r W X Y)
include h

theorem dot {U V : Fin 3 → K} {s t a c d e : K}
    (first : ∀ i, U i = s*W i+a*X i+c/2*Y i)
    (last : ∀ i, V i = t*W i+d*X i+e/2*Y i) :
    pair r U V = s*t*pair r W W + a*d + c*e/2 := by
  rw [sym r U V,JointThreeBasis.replace first,sym r V W,sym r V X,sym r V Y,
    JointThreeBasis.replace last,JointThreeBasis.replace last,JointThreeBasis.replace last,
    sym r W X,sym r W Y,sym r Y X,h.xw,h.yw,h.xx,h.xy,h.yy]
  ring

variable (t : Table W X Y b ρ A B C D u v w)
include t

theorem fourth :
    pair r (prod b X X) (prod b X X) = u*ρ+A^2+B^2/2 ∧
    pair r (prod b X Y) (prod b X Y) = B^2+C^2/2 ∧
    pair r (prod b Y Y) (prod b Y Y) = 4*(u*ρ)+C^2+D^2/2 := by
  obtain ⟨a,c,d⟩ := weights h t
  have le := (constants h t).2
  rw [dot h t.first t.first,dot h t.mixed t.mixed,dot h t.last t.last]
  refine ⟨?_,?_,?_⟩
  · linear_combination u*a
  · linear_combination v*c
  linear_combination w*d + 2*le

theorem relation : 2*(u*ρ) + A*C+B*D/2 = B^2+C^2/2 := by
  have eq := commutes r b X Y
  rw [dot h t.first t.last,(fourth h t).2.1] at eq
  linear_combination eq - u * (weights h t).2.2

theorem horizon (zero : u*ρ = 0) (aa : A = 0) (bb : B = 0) (cc : C = 0) (dd : D = 0)
    (unit : ∀ i, X i ^ 2+Y i ^ 2 = 1) :
    ∀ i, b i = 0 := by
  have ww := (constants h t).2
  intro i
  have e := congrArg (b i * ·) (t.first i)
  have f := congrArg (b i * ·) (t.last i)
  rw [prod,aa,bb] at e
  rw [prod,cc,dd] at f
  have low : (b i)^2 = 0 := by
    linear_combination e + f - (b i)^2 * unit i + (u+w)*t.scale i + 3*zero + ww
  exact sq_eq_zero_iff.mp low

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeMoments
