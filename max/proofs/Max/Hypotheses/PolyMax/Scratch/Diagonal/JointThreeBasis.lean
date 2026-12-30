import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceMap

/-! # Three signed weights and two resolved coordinates

Use a scaled balance column W. Its signed square length can
vanish. The two other columns suffice to read off coefficients
without division by that length.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBasis

open Finset Matrix
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K]
  {r W X Y b : Fin 3 → K} {ρ : K}

def pair (r X Y : Fin 3 → K) := ∑ i, r i * X i * Y i

def frame (W X Y : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i => ![W i,X i,Y i]

structure Axes (r W X Y : Fin 3 → K) : Prop where
  nz : ∃ i, W i ≠ 0
  xw : pair r X W = 0
  yw : pair r Y W = 0
  xx : pair r X X = 1
  xy : pair r X Y = 0
  yy : pair r Y Y = 2

theorem sym (r X Y : Fin 3 → K) : pair r X Y = pair r Y X :=
  sum_congr rfl fun i _ => by ring

theorem replace {Z U : Fin 3 → K} {d e f : K}
    (eq : ∀ i, U i = d*W i + e*X i + f*Y i) :
    pair r Z U = d*pair r Z W + e*pair r Z X + f*pair r Z Y := by
  rw [pair,pair,pair,pair,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [eq]; ring

theorem eval (W X Y a : Fin 3 → K) (i : Fin 3) :
    (frame W X Y *ᵥ a) i = a 0*W i + a 1*X i + a 2*Y i := by
  simp [frame,mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

namespace Axes
variable (h : Axes r W X Y)
include h

theorem coordinates (a : Fin 3 → K) :
    pair r X (frame W X Y *ᵥ a) = a 1 ∧ pair r Y (frame W X Y *ᵥ a) = 2*a 2 := by
  rw [replace (eval W X Y a),replace (eval W X Y a),
    sym r Y X,h.xw,h.yw,h.xx,h.xy,h.yy]
  constructor <;> ring

variable [CharZero K]

theorem independent : IsUnit (frame W X Y) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a c eq
  obtain ⟨i,hi⟩ := h.nz
  have l := h.coordinates a
  rw [eq,(h.coordinates c).1,(h.coordinates c).2] at l
  have h₂ := mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) l.2
  have z := congrFun eq i
  rw [eval,eval,l.1,h₂] at z
  have h₀ := mul_right_cancel₀ hi (add_right_cancel (add_right_cancel z))
  funext j
  fin_cases j
  · exact h₀
  · exact l.1.symm
  exact h₂.symm

theorem expand (U : Fin 3 → K) :
    ∃ t : K, ∀ i, U i = t*W i + pair r X U*X i + pair r Y U/2*Y i := by
  obtain ⟨a,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h.independent U
  refine ⟨a 0,fun i => ?_⟩
  rw [(h.coordinates a).1,(h.coordinates a).2,eval]
  ring

end Axes

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBasis
