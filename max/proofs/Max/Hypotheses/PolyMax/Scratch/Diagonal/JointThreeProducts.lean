import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBasis

/-! # Reduce fourth moments by multiplication on the three labels

The inverse radius b need not be a unit. We only use the
identity bᵢ Wᵢ = ρ, with one scalar ρ shared by all labels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeProducts

open Finset Matrix JointThreeBasis
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K]
  {r W X Y b : Fin 3 → K} {ρ A B C D u v w : K}

def prod (b X Y : Fin 3 → K) (i : Fin 3) := b i * X i * Y i

structure Table (W X Y b : Fin 3 → K) (ρ A B C D u v w : K) : Prop where
  scale : ∀ i, b i * W i = ρ
  first : ∀ i, prod b X X i = u*W i + A*X i + B/2*Y i
  mixed : ∀ i, prod b X Y i = v*W i + B*X i + C/2*Y i
  last : ∀ i, prod b Y Y i = w*W i + C*X i + D/2*Y i

theorem tables [CharZero K] (h : Axes r W X Y) (scale : ∀ i, b i * W i = ρ) :
    ∃ u v w : K, Table W X Y b ρ (pair r X (prod b X X)) (pair r Y (prod b X X))
      (pair r Y (prod b X Y)) (pair r Y (prod b Y Y)) u v w := by
  obtain ⟨u,hu⟩ := h.expand (prod b X X)
  obtain ⟨v,hv⟩ := h.expand (prod b X Y)
  obtain ⟨w,hw⟩ := h.expand (prod b Y Y)
  have eq (Z : Fin 3 → K) : pair r X (prod b Z Y) = pair r Y (prod b X Z) :=
    sum_congr rfl fun i _ => by unfold prod; ring
  rw [eq] at hv hw
  exact ⟨u,v,w,scale,hu,hv,hw⟩

theorem scaled (scale : ∀ i, b i * W i = ρ) (r X Y : Fin 3 → K) :
    pair r W (prod b X Y) = ρ * pair r X Y := by
  unfold pair
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by unfold prod; rw [← scale i]; ring

theorem commutes (r b X Y : Fin 3 → K) :
    pair r (prod b X X) (prod b Y Y) = pair r (prod b X Y) (prod b X Y) :=
  sum_congr rfl fun i _ => by unfold prod; ring

variable [CharZero K] (h : Axes r W X Y) (t : Table W X Y b ρ A B C D u v w)
include h t

theorem weights : u * pair r W W = ρ ∧ v * pair r W W = 0 ∧
    w * pair r W W = 2*ρ := by
  have f := scaled t.scale r X X
  have m := scaled t.scale r X Y
  have l := scaled t.scale r Y Y
  rw [JointThreeBasis.replace t.first] at f
  rw [JointThreeBasis.replace t.mixed] at m
  rw [JointThreeBasis.replace t.last] at l
  rw [sym r W X,sym r W Y,h.xw,h.yw,h.xx] at f
  rw [sym r W X,sym r W Y,h.xw,h.yw,h.xy] at m
  rw [sym r W X,sym r W Y,h.xw,h.yw,h.yy] at l
  exact ⟨by linear_combination f,by linear_combination m,by linear_combination l⟩

theorem constants : v*ρ = 0 ∧ w*ρ = 2*(u*ρ) := by
  obtain ⟨l,m,k⟩ := weights h t
  constructor
  · linear_combination u * m - v * l
  linear_combination u * k - w * l

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeProducts
