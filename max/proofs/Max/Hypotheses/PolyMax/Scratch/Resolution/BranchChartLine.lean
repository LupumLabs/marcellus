import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartMap

/-! # The inverse image of the central line

For each axial height the line is the unique solution of the two
transverse field equations in the chart. The scalar residual is the
remaining field component. Comparing an arbitrary point with the
line costs at most twice its original field norm in this residual.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartLine

open Electrostatics Conditioned SplitScale BranchCone BranchEigen BranchChart
open BranchChartMap BranchChartPlane Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y z e : Space} {t : ℝ}

/-- Radius of the interval covered by the chart in both axial directions. -/
def radius (p : Fin n → Space) (x : Space) (M : ℕ) := reach p x M / 4

/-- Height interval used for the scalar reduction. -/
def segment (p : Fin n → Space) (x : Space) (M : ℕ) :=
  Icc (-radius p x M) (radius p x M)

/-- A physical inverse chart. The exponent M may exceed the transverse loss L. -/
structure Param (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (L M : ℕ) where
  B : Space →L[ℝ] Space
  P : OpenPartialHomeomorph Space Space
  live : ∃ i, q i ≠ 0
  root : Equilibrium p q x
  axis : Axis p q x e
  inv : Inverse p q x e L B
  le : L ≤ M
  coe : (P : Space → Space) = coord p q x e B
  source : P.source = ball x (reach p x M)
  target : closedBall 0 (radius p x M) ⊆ P.target

theorem obtain_param (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (axis : Axis p q x e) (gain : Transverse p q x e L) (le : L ≤ M) :
    Nonempty (Param p q x e L M) := by
  obtain ⟨B,inv⟩ := exists_inverse live root.1 axis gain
  obtain ⟨P,coe,src,tgt⟩ := chart live root inv le
  exact ⟨⟨B,P,live,root,axis,inv,le,coe,src,tgt⟩⟩

variable (c : Param p q x e L M)

/-- The canonical line lift in physical space. -/
def path (t : ℝ) := c.P.symm (t • e)

/-- Remaining scalar field equation on the central line. -/
def residual (t : ℝ) := ⟪e,field p q (path c t)⟫

theorem axis_mem (ht : t ∈ segment p x M) : t • e ∈ c.P.target := by
  apply c.target
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,c.axis.1,mul_one]
  exact abs_le.mpr ht

theorem inside (ht : t • e ∈ c.P.target) : dist x (path c t) < reach p x M := by
  have h := c.P.map_target ht
  rw [c.source,mem_ball,dist_comm] at h
  exact h

theorem project (ht : t • e ∈ c.P.target) : coord p q x e c.B (path c t) = t • e := by
  rw [← c.coe]
  exact c.P.right_inv ht

theorem axial (ht : t • e ∈ c.P.target) : height x e (path c t) = t := by
  have h := congrArg (fun v => ⟪e,v⟫) (project c ht)
  simp [coord,inner_add_right,c.inv.ortho,real_inner_smul_right,c.axis.1] at h
  exact h

theorem lifted (ht : t • e ∈ c.P.target) : field p q (path c t) = residual c t • e := by
  have eq := project c ht
  rw [coord,axial c ht] at eq
  have kill := add_eq_left.mp eq
  have h := c.inv.right (field p q (path c t))
  rw [kill,map_zero,perp] at h
  exact sub_eq_zero.mp h.symm

theorem center : path c 0 = x := by
  have h : x ∈ c.P.source := by
    rw [c.source]
    exact mem_ball_self (reach_pos c.root.1 _)
  have eq : c.P x = 0 := by rw [c.coe,BranchChartMap.zero c.root]
  rw [path,zero_smul,← eq,c.P.left_inv h]

/-- Projecting off the transverse error after the chart inversion cancels the large linear term. -/
theorem compare (hy : dist x y ≤ radius p x M) :
    |residual c (height x e y)| ≤ 2 * ‖field p q y‖ := by
  have rp := reach_pos c.root.1 M
  have yr : dist x y ≤ reach p x M := by unfold radius at hy; linarith
  let a := height x e y
  let z := path c a
  have mem := axis_mem c (t := a) (abs_le.mp ((norm_height x y c.axis.1).trans hy))
  have zr : dist x z ≤ reach p x M := (inside c mem).le
  have eq : ⟪e,z-y⟫ = 0 := by
    have same : height x e z = height x e y := axial c mem
    unfold height at same
    rw [inner_sub_right,inner_sub_right] at same
    rw [inner_sub_right]
    linarith
  have low := lower c.live c.root.1 c.inv c.le zr yr
  change _ ≤ 2 * ‖_ - coord p q x e c.B (path c a)‖ at low
  rw [project c mem,coord,add_sub_cancel_left,dist_eq_norm] at low
  let F := field p q
  let D := fderiv ℝ F x
  have bound : slope p q x * ‖z-y‖ ≤ 2 * ((2:ℝ)^M * ‖F y‖) := by
    have top := (c.inv.bound (F y)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) c.le) (norm_nonneg _))
    linarith only [top,mul_le_mul_of_nonneg_left low (slope_pos c.live c.root.1).le]
  have err : ‖F z - F y - D (z-y)‖ ≤ ‖F y‖ := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^M)
    linarith only [bound,BranchChartMap.error c.live c.root.1 yr zr]
  have orth : ⟪e,D (z-y)⟫ = 0 := by
    obtain ⟨r,hr⟩ := c.axis.2
    rw [← symmetric_fderiv_field c.root.1 q,hr,real_inner_smul_left,eq,mul_zero]
  have a1 := abs_real_inner_le_norm e (F z - F y - D (z-y))
  have a2 := abs_real_inner_le_norm e (F y)
  rw [inner_sub_right,inner_sub_right,orth,sub_zero,c.axis.1,one_mul] at a1
  rw [c.axis.1,one_mul] at a2
  change |⟪e,F z⟫| ≤ 2 * ‖F y‖
  have tri := abs_add_le (⟪e,F z⟫ - ⟪e,F y⟫) ⟪e,F y⟫
  rw [sub_add_cancel] at tri
  linarith only [tri,a1,a2,err]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartLine
