import Max.Hypotheses.Electrostatics.Kelvin
import Max.Hypotheses.PolyMax.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! # Concyclic sites and the potential identity

Project any sphere center onto the site plane. Write `d` for the
displacement from the projected center to `x`. The common squared
distance offset `B` vanishes exactly on the circle.
-/

namespace Max.Hypotheses.PolyMax.CircleSites

open Electrostatics Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x d m : Space} {B : ℝ}

open EuclideanGeometry

def Relation (p : Fin n → Space) (x d : Space) (B : ℝ) : Prop :=
  ∀ i, ‖x - p i‖ ^ 2 = B + 2 * ⟪d,x - p i⟫

theorem relation (circ : Concyclic (range p)) (unit : ‖m‖ = 1)
    (perp : ∀ i, ⟪m,x - p i⟫ = 0) : ∃ d B, ⟪m,d⟫ = 0 ∧ Relation p x d B := by
  obtain ⟨c,r,eq⟩ := circ.Cospherical
  refine ⟨x - c - ⟪m,x - c⟫ • m,r ^ 2 - ‖x - c‖ ^ 2,?_,fun i => ?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,
      mul_one,sub_self]
  have dist : ‖(x - c) - (x - p i)‖ = r := by
    rw [sub_sub_sub_cancel_left,← dist_eq_norm]
    exact eq _ (mem_range_self i)
  rw [inner_sub_left,real_inner_smul_left,perp,mul_zero,sub_zero,← dist,norm_sub_sq_real (x-c)]
  ring

theorem Relation.ne (a : Relation p x d 0) (i : Fin n) (off : x ≠ p i) : d ≠ 0 := by
  rintro rfl
  have := a i
  rw [inner_zero_left,mul_zero,zero_add] at this
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)) this

theorem Relation.shift (a : Relation p x d B) (v : Space) :
    Relation p (x + v) (d + v) (B - 2 * ⟪d,v⟫ - ‖v‖ ^ 2) := by
  intro i
  rw [add_sub_right_comm,norm_add_sq_real,a i,inner_add_left,inner_add_right,
    inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm v (x - p i)]
  ring

theorem Relation.potential (a : Relation p x d B) (q : Fin n → ℝ) :
    Kelvin.potential p q x = B * (∑ i, weight p q x i) + 2 * ⟪d,field p q x⟫ := by
  rw [Kelvin.potential,field,inner_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,mul_comm (weight p q x i),← mul_assoc, ← add_mul]
  have eq := a i
  rw [← dist_eq_norm] at eq
  rw [← eq,weight]
  by_cases h : dist x (p i) = 0
  · simp [h]
  field_simp

theorem normal_component (perp : ∀ i, ⟪m,x - p i⟫ = 0) (v : Space) (q : Fin n → ℝ) :
    ⟪m,field p q (x + v)⟫ = ⟪m,v⟫ * ∑ i, weight p q (x + v) i := by
  rw [field,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,add_sub_right_comm,inner_add_right,perp,zero_add,mul_comm]

end
end Max.Hypotheses.PolyMax.CircleSites
