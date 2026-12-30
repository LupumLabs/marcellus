import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellLine

/-! # A circle on which all source distances scale together

The height t and horizontal displacement b satisfy b²+t²=b/4.
For coplanar sources with 8⟪u,pᵢ−x⟫=1+7rᵢ² the corresponding
distance ratios are identical. The pole-free interval covers the
whole guaranteed physical chart, with room to compare nearby paths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleFrame

open Electrostatics SplitScale BranchChart BranchChartLine BranchJetShell
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x e u : Space} {t : ℝ}

structure Frame (p : Fin n → Space) (x e u : Space) : Prop where
  unit : ‖e‖ = 1
  horiz : ‖u‖ = 1
  orth : ⟪e,u⟫ = 0
  plane : Planar p x e
  law : ∀ i, 8*⟪u,p i-x⟫ = 1+7*dist x (p i)^2

def bump (t : ℝ) := (1-Real.sqrt (1-64*t^2))/8
def scale (t : ℝ) := Real.sqrt (1-7*bump t/4)
def point (x e u : Space) (t : ℝ) := x + (bump t • u + t • e)

theorem arc (near : |t| ≤ 1/8) :
    0 ≤ bump t ∧ bump t ≤ 1/8 ∧ bump t ^ 2 + t^2 = bump t/4 := by
  have le : 0 ≤ 1-64*t^2 := by nlinarith [sq_abs t,abs_nonneg t]
  have sq := Real.sq_sqrt le
  have pos := Real.sqrt_nonneg (1-64*t^2)
  unfold bump
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg t]
  · linarith
  · linarith

theorem narrow (near : |t| ≤ 1/16) :
    0 ≤ bump t ∧ bump t ≤ 8*t^2 ∧ bump t ≤ |t| / 2 := by
  obtain ⟨a,b,c⟩ := arc (show |t| ≤ 1/8 by linarith)
  have bd : bump t ≤ 8*t^2 := by nlinarith
  exact ⟨a,bd,bd.trans (by nlinarith [sq_abs t,abs_nonneg t])⟩

theorem positive (near : |t| ≤ 1/8) : 1/2 ≤ scale t ∧ scale t ≤ 1 := by
  obtain ⟨a,b,_⟩ := arc near
  unfold scale
  have le : 0 ≤ 1-7*bump t/4 := by linarith
  have sq := Real.sq_sqrt le
  have pos := Real.sqrt_nonneg (1-7*bump t/4)
  constructor <;> nlinarith

variable (h : Frame p x e u)

include h in
theorem distances (i : Fin n) : 1/7 ≤ dist x (p i) ∧ dist x (p i) ≤ 1 := by
  have high := real_inner_le_norm u (p i-x)
  rw [h.horiz,one_mul,← dist_eq_norm,dist_comm] at high
  have eq := h.law i
  constructor <;> nlinarith

include h in
theorem off (i : Fin n) : x ≠ p i :=
  dist_pos.mp (lt_of_lt_of_le (by norm_num) (distances h i).1)

include h in
theorem height (t : ℝ) : BranchChart.height x e (point x e u t) = t := by
  simp [BranchChart.height,point,inner_add_right,real_inner_smul_right,h.orth,h.unit]

include h in
theorem near_point (small : |t| ≤ 1/16) : dist x (point x e u t) ≤ 2*|t| := by
  rw [point,dist_self_add_right]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,h.unit,h.horiz,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (narrow small).1]
  linarith [(narrow small).2.2,abs_nonneg t]

include h in
theorem scaled (small : |t| ≤ 1/8) (i : Fin n) :
    dist (point x e u t) (p i) = dist x (p i) * scale t := by
  have pos : 0 ≤ scale t := (show (0:ℝ) ≤ 1/2 by norm_num).trans (positive small).1
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg pos)).mp
  have b := (arc small).2.1
  have eq : point x e u t - p i = bump t • u + t • e - (p i-x) := by unfold point; abel
  have zero : ⟪e,p i-x⟫ = 0 := by rw [← neg_sub,inner_neg_right,h.plane i,neg_zero]
  rw [dist_eq_norm,eq,norm_sub_sq_real,norm_add_sq_real,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,h.unit,h.horiz,mul_one,mul_one,sq_abs,sq_abs,
    real_inner_smul_right,real_inner_smul_left,real_inner_comm e u,h.orth,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,zero,← dist_eq_norm,dist_comm (p i) x,
    mul_pow,scale,Real.sq_sqrt (by linarith : 0 ≤ 1-7*bump t/4)]
  linarith only [(arc small).2.2,congrArg (fun r : ℝ => bump t*r) (h.law i)]

include h in
theorem small [NeZero n] {M : ℕ} (near : |t| ≤ radius p x M) : |t| ≤ 1/16 := by
  have d := (nearest p x 0).trans (distances h 0).2
  unfold radius at near
  linarith [tight (off h) M]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleFrame
