import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexChart

/-! # The holomorphic transverse branch on the full fivefold disk

The inverse of the lifted coordinate map extends the actual physical
path, including both endpoints of the certified real interval. Its
complex displacement is bounded by twice the modulus of the height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexLine

open SplitScale BranchChartLine BranchComplexVector BranchComplexChart

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {z : ℂ} {t : ℝ}

theorem line (C : Param p q x e L M) (z : ℂ) : ‖z • embed e‖ ≤ ‖z‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((BranchComplexVector.size e).trans_eq C.axis.1)

theorem target (C : Param p q x e L M) (near : ‖z‖ ≤ 5*radius p x M) :
    ‖z • embed e‖ ≤ box p x M/4 := by
  apply (line C z).trans
  unfold radius at near
  unfold box
  linarith [reach_pos C.root.1 M]

variable {C : Param p q x e L M} (D : Lift C)

/-- The complex displacement from the original root. -/
def curve (z : ℂ) : V := D.P.symm (z • embed e)

theorem inside (near : ‖z‖ ≤ 5*radius p x M) : ‖curve D z‖ < box p x M :=
  BranchComplexInverse.inside D (target C near)

theorem bound (near : ‖z‖ ≤ 5*radius p x M) : ‖curve D z‖ ≤ 2*‖z‖ :=
  (BranchComplexInverse.bound D (target C near)).trans
    (mul_le_mul_of_nonneg_left (line C z) (by norm_num))

theorem fixed (near : ‖z‖ ≤ 5*radius p x M) : transform C (curve D z) = z • embed e :=
  BranchComplexInverse.right D (target C near)

theorem smooth (near : ‖z‖ ≤ 5*radius p x M) : DifferentiableAt ℂ (curve D) z :=
  (BranchComplexInverse.smooth D (target C near)).comp z
    (differentiableAt_id.smul_const (embed e))

theorem physical (near : |t| ≤ radius p x M) :
    curve D t = embed (path C t - x) := by
  have mem := axis_mem C (abs_le.mp near)
  have src : embed (path C t - x) ∈ D.P.source := by
    rw [D.source,Metric.mem_ball,dist_zero_right]
    apply (BranchComplexVector.size _).trans_lt
    rw [← dist_eq_norm,dist_comm,box]
    linarith [BranchChartLine.inside C mem,reach_pos C.root.1 M]
  have eq : D.P (embed (path C t - x)) = (t:ℂ) • embed e := by
    rw [D.coe,BranchComplexChart.real,add_sub_cancel,← BranchComplexVector.scalar]
    exact congrArg embed (C.P.right_inv mem)
  rw [curve,← eq,D.P.left_inv src]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexLine
