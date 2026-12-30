import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleFrame

/-! # Exact field and eigenvalue records along the common-ratio circle

The entire field on the circle is determined by its value at the
base and the normal eigenvalue there. When the base is an equilibrium,
that eigenvalue vanishes precisely in the case of a full equilibrium arc.
No symmetry of the charges or distinctness of the sites is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleField

open Electrostatics BranchCircleFrame BranchChartLine BranchEigen Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u : Space} {t : ℝ} (h : Frame p x e u)

def value (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) := ∑ i, weight p q x i
def gain (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t : ℝ) :=
  value p q x / BranchCircleFrame.scale t ^ 3

include h in
theorem derivative (q : Fin n → ℝ) :
    fderiv ℝ (field p q) x e = value p q x • e := by
  rw [fderiv_field (off h),jacobian_apply,value,sum_smul]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm e (x-p i),h.plane i,mul_zero,zero_smul,sub_zero]
  rfl

include h in
theorem axis (q : Fin n → ℝ) : Axis p q x e :=
  ⟨h.unit,value p q x,derivative h q⟩

include h in
theorem away (near : |t| ≤ 1/8) : ∀ i, point x e u t ≠ p i := by
  intro i
  apply dist_pos.mp
  rw [scaled h near]
  exact mul_pos (dist_pos.mpr (off h i)) (lt_of_lt_of_le (by norm_num) (positive near).1)

include h in
theorem law (q : Fin n → ℝ) (near : |t| ≤ 1/8) :
    field p q (point x e u t) = (BranchCircleFrame.scale t ^ 3)⁻¹ • field p q x +
      gain p q x t • (bump t • u + t • e) := by
  rw [field,field,gain,value,div_eq_inv_mul,← smul_smul,smul_sum,sum_smul,smul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [weight,scaled h near,mul_pow,weight,
    show q i / (dist x (p i)^3*BranchCircleFrame.scale t^3) =
      (BranchCircleFrame.scale t ^ 3)⁻¹ * (q i / dist x (p i)^3) by ring,
    point,mul_smul]
  module

include h in
theorem centered (root : Equilibrium p q x) (near : |t| ≤ 1/8) :
    field p q (point x e u t) = gain p q x t • (bump t • u + t • e) := by
  rw [law h q near,root.2,smul_zero,zero_add]

include h in
theorem equilibrium (root : Equilibrium p q x) (near : |t| ≤ 1/8) :
    Equilibrium p q (point x e u t) ↔ value p q x = 0 ∨ t = 0 := by
  have pos := lt_of_lt_of_le (show (0:ℝ) < 1/2 by norm_num) (positive near).1
  refine ⟨fun eq => ?_,fun eq => ⟨away h near,?_⟩⟩
  · have same := eq.2
    rw [centered h root near,gain,smul_eq_zero] at same
    rcases same with a|a
    · exact .inl ((div_eq_zero_iff.mp a).resolve_right (pow_ne_zero _ pos.ne'))
    have ht := height h t
    rw [point,a,add_zero,BranchChart.height,sub_self,inner_zero_right] at ht
    exact .inr ht.symm
  rcases eq with a|rfl
  · rw [centered h root near,gain,a,zero_div,zero_smul]
  simpa [point,bump] using root.2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleField
