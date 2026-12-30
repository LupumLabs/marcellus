import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRegular
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRatios

/-! # The missing fourth ratio is automatic

When the five adjustment equations vanish, the signed inverse-cube
weights kill every squared-distance sample. With a live first label
this determines its squared distance from the other three. Thus
the ratio chart produces a real equilibrium at every small height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleBalanced

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleEdit BranchCircleSystem BranchCircleRatios Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

structure Balanced (a : Data 4) (y : Space) : Prop where
  root : Equilibrium a.1 a.2 y
  sum : scalar a y 3 = 0
  moment : scalar a y 1 = 0
  active : a.2 0 ≠ 0

variable {a : Data 4} {y z : Space} {t : ℝ}

theorem vanish (h : Balanced a y) (z : Space) :
    ∑ i, weight a.1 a.2 y i * ‖z-a.1 i‖^2 = 0 := by
  have eq : ∑ i, weight a.1 a.2 y i * ‖z-a.1 i‖^2 =
      scalar a y 3 * ‖z-y‖^2 + 2*⟪z-y,field a.1 a.2 y⟫ + scalar a y 1 := by
    rw [field,inner_sum,scalar,scalar,sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show z-a.1 i = z-y+(y-a.1 i) by abel,norm_add_sq_real,
      real_inner_smul_right,weight,← dist_eq_norm y (a.1 i)]
    have nz := dist_ne_zero.mpr (h.root.1 i)
    field_simp
  rw [eq,h.root.2,h.sum,h.moment,inner_zero_right]
  ring

theorem missing (h : Balanced a y) (x : Space) :
    ∑ i, weight a.1 a.2 y i * diff (a.1,y) x i = 0 := by
  have eq : ∑ i, weight a.1 a.2 y i * diff (a.1,y) x i =
      (∑ i, weight a.1 a.2 y i * ‖x-a.1 i‖^2) * ‖y-a.1 1‖^2 -
      (∑ i, weight a.1 a.2 y i * ‖y-a.1 i‖^2) * ‖x-a.1 1‖^2 := by
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [diff]
    ring
  rw [eq,vanish h x,vanish h y,zero_mul,zero_mul,sub_zero]

theorem equation (h : Balanced a y) (hit : ratios (a.1,y) z = t • e) :
    (∀ i, diff (a.1,y) z i = 0) ∧ ⟪e,z⟫ = t := by
  have eq := sub_eq_zero.mpr hit
  rw [ratios,add_sub_assoc,← sub_smul] at eq
  obtain ⟨a2,a3,ht⟩ := coords _ _ _ eq
  have a1 : diff (a.1,y) z 1 = 0 := sub_self _
  have sum := missing h z
  rw [Fin.sum_univ_four,a1,a2,a3,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at sum
  have live : weight a.1 a.2 y 0 ≠ 0 :=
    div_ne_zero h.active (pow_ne_zero _ (dist_ne_zero.mpr (h.root.1 _)))
  have a0 := (mul_eq_zero.mp sum).resolve_left live
  refine ⟨?_,sub_eq_zero.mp ht⟩
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem point (h : Balanced a y) (off : z ≠ a.1 1) (hit : ratios (a.1,y) z = t • e) :
    Equilibrium a.1 a.2 z ∧ ⟪e,z⟫ = t := by
  obtain ⟨eq,ht⟩ := equation h hit
  have yp := dist_pos.mpr (h.root.1 1)
  have zp := dist_pos.mpr off
  refine ⟨BranchCircleSites.preserve h.root h.sum (div_pos zp yp) ?_,ht⟩
  intro i
  have d := sub_eq_zero.mp (eq i)
  simp only [← dist_eq_norm] at d
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow,div_pow,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  exact d

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleBalanced
