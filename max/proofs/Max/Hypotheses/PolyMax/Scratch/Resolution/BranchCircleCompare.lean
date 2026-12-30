import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleField

/-! # An off-branch estimate at every trial point of the right height

The axial field discrepancy on the true inverse path costs at most
the transverse field of the trial point. For the common-ratio circle
this is proportional to the horizontal displacement b(t), which is
quadratic at the centre. These bounds hold throughout the chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCompare

open Electrostatics Conditioned SplitScale BranchChart BranchChartLine BranchCircleFrame
open BranchCircleField
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u y v : Space} {t a : ℝ} (C : Param p q x e L M)

theorem distance (near : |t| ≤ radius p x M) (hy : dist x y ≤ reach p x M)
    (level : BranchChart.height x e y = t) (eq : field p q y = a • e + v) :
    slope p q x * ‖path C t-y‖ ≤ 2*(2:ℝ)^L * ‖v‖ := by
  have mem := axis_mem C (abs_le.mp near)
  have low := BranchChartMap.lower C.live C.root.1 C.inv C.le (inside C mem).le hy
  rw [dist_eq_norm,project C mem,BranchChartMap.coord,level,eq,map_add,map_smul,
    C.inv.zero,smul_zero,zero_add,add_sub_cancel_left] at low
  linarith only [mul_le_mul_of_nonneg_left low (slope_pos C.live C.root.1).le,C.inv.bound v]

theorem axial (near : |t| ≤ radius p x M) (hy : dist x y ≤ reach p x M)
    (level : BranchChart.height x e y = t) (eq : field p q y = a • e + v)
    (orth : ⟪e,v⟫ = 0) : |residual C t-a| ≤ ‖v‖ := by
  have mem := axis_mem C (abs_le.mp near)
  have in_plane : ⟪e,path C t-y⟫ = 0 := by
    have h := BranchChartLine.axial C mem
    rw [BranchChart.height,inner_sub_right] at level h
    rw [inner_sub_right]
    linarith
  have kill : ⟪e,fderiv ℝ (field p q) x (path C t-y)⟫ = 0 := by
    obtain ⟨r,hr⟩ := C.axis.2
    rw [← symmetric_fderiv_field C.root.1 q,hr,real_inner_smul_left,in_plane,mul_zero]
  have le := abs_real_inner_le_norm e (field p q (path C t)-field p q y-
    fderiv ℝ (field p q) x (path C t-y))
  rw [inner_sub_right,inner_sub_right,kill,sub_zero,C.axis.1,one_mul] at le
  have h : ⟪e,field p q y⟫ = a := by
    rw [eq,inner_add_right,orth,add_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,C.axis.1]
    ring
  rw [h] at le
  apply le.trans
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^M by positivity)
  apply (BranchChartMap.error C.live C.root.1 hy (inside C mem).le).trans
  linarith only [distance C near hy level eq,mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) C.le) (norm_nonneg v)]

variable (h : Frame p x e u)

include h in
theorem error (near : |t| ≤ radius p x M) :
    |residual C t - gain p q x t*t| ≤ |gain p q x t| * bump t := by
  have sm := small h near
  have big : |t| ≤ 1/8 := by linarith
  have close : dist x (point x e u t) ≤ reach p x M := by
    unfold BranchChartLine.radius at near
    linarith [near_point h sm,reach_pos C.root.1 M]
  have eq : field p q (point x e u t) =
      (gain p q x t*t) • e + (gain p q x t*bump t) • u := by
    rw [centered h C.root big]
    module
  have bd := axial C near close (BranchCircleFrame.height h t) eq (by
    rw [real_inner_smul_right,h.orth,mul_zero])
  rwa [norm_smul,h.horiz,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (narrow sm).1] at bd

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCompare
