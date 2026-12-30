import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexLine

/-! # A uniform analytic disk for the actual reduced field

The axial eigenvalue accounts for the entire linear term, including
on a bent inverse branch. The quadratic error uses the unsigned slope
and the source gap at the centre alone. The outer circle can therefore
be taken at five times any radius up to the full real chart radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexResidual

open Electrostatics Conditioned SplitScale BranchChartLine BranchComplexVector
open BranchComplexField BranchComplexChart BranchComplexLine
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {z : ℂ} {t ρ : ℝ}

def eigen (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) :=
  ⟪e,fderiv ℝ (field p q) x e⟫

theorem linear (C : Param p q x e L M) (u : Space) :
    ⟪e,fderiv ℝ (field p q) x u⟫ = eigen p q x e * ⟪e,u⟫ := by
  obtain ⟨r,hr⟩ := C.axis.2
  rw [← symmetric_fderiv_field C.root.1 q,hr,real_inner_smul_left,eigen,hr]
  simp [real_inner_smul_right,C.axis.1]

variable {C : Param p q x e L M} (D : Lift C)

/-- Analytic continuation of the reduced scalar equation. -/
def extension (z : ℂ) :=
  (eigen p q x e : ℂ)*z + dot (embed e) (remainder p q x (curve D z))

theorem physical (near : |t| ≤ radius p x M) :
    extension D t = (residual C t : ℂ) := by
  have ht := axial C (axis_mem C (abs_le.mp near))
  rw [extension,BranchComplexLine.physical D near,BranchComplexField.physical C.root.1,
    BranchComplexVector.physical,add_sub_cancel,C.root.2,sub_zero,inner_sub_right,linear C,
    show ⟪e,path C t - x⟫ = t from ht,BranchChartLine.residual]
  push_cast
  ring

theorem smooth (near : ‖z‖ ≤ 5*radius p x M) :
    DifferentiableAt ℂ (extension D) z := by
  have d := (BranchComplexBounds.smooth C.root.1 q (ratios M)
    (keep (BranchComplexLine.inside D near))).comp z (BranchComplexLine.smooth D near)
  apply DifferentiableAt.add ((differentiableAt_const _).mul differentiableAt_id)
  apply DifferentiableAt.fun_sum
  intro i _
  exact (differentiableAt_const _).mul ((differentiableAt_pi.mp d) i)

theorem error (near : ‖z‖ ≤ 5*radius p x M) :
    gap p x * ‖extension D z - (eigen p q x e : ℂ)*z‖ ≤
      49152*slope p q x*‖z‖^2 := by
  have gp := gap_pos C.root.1
  have sp := slope_pos C.live C.root.1
  have le := (keep (BranchComplexLine.inside D near)).trans
    (mul_le_mul_of_nonneg_right (ratios M) gp.le)
  have small : 32*‖curve D z‖ ≤ gap p x := by linarith
  have quad := BranchComplexBounds.quadratic C.root.1 q small
  have size := pow_le_pow_left₀ (norm_nonneg _) (BranchComplexLine.bound D near) 2
  rw [extension,add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_left (BranchComplexVector.bound _ _) gp.le).trans
  have unit := (BranchComplexVector.size e).trans_eq C.axis.1
  linarith only [quad,mul_le_mul_of_nonneg_left size sp.le,
    mul_le_mul_of_nonneg_right unit (mul_nonneg gp.le
      (norm_nonneg (remainder p q x (curve D z))))]

def ceiling (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (ρ : ℝ) :=
  |eigen p q x e| * (5*ρ) + 49152*slope p q x*(5*ρ)^2/gap p x

theorem disk (rp : 0 < ρ) (fits : ρ ≤ radius p x M) :
    BranchJetDisk.Disk C (extension D) ρ (ceiling p q x e ρ) := by
  refine ⟨rp,fits,fun _ near => physical D (near.trans fits),?_,?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (smooth D (hz.trans (by linarith))).differentiableWithinAt
  intro z hz
  rw [Metric.mem_sphere,dist_zero_right] at hz
  have err := error D (show ‖z‖ ≤ 5*radius p x M by linarith)
  rw [hz] at err
  apply (norm_le_norm_sub_add _ ((eigen p q x e : ℂ)*z)).trans
  rw [ceiling]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz,add_comm]
  exact add_le_add le_rfl ((le_div_iff₀' (gap_pos C.root.1)).mpr err)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexResidual
