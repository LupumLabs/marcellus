import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCompare
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendOrder

/-! # Exact straight coefficients through twice the transverse order minus two

If the transverse restriction on the straight axis vanishes through
degree d, every scalar coefficient through degree 2d transfers unchanged
to the actual inverse branch. Only the first d+1 vector tests at the
centre are needed, with no assumption that the branch stays straight.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendTransfer

open Electrostatics Conditioned SplitScale BranchBendForce BranchChartLine
open BranchBendOrder BranchBendCompare HeightAdaptiveAxial Filter Topology

set_option autoImplicit false
noncomputable section

variable {n L M k d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {t : ℝ} (C : Param p q x e L M)

theorem positive (off : ∀ i, x ≠ p i) (M : ℕ) : 0 < radius p x M :=
  div_pos (reach_pos off M) (by norm_num)

theorem loss (low : Quiet (transverse p q x e) (d+1)) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ‖residual C t - curve p q x e t‖ ≤ A*|t|^(2*d+1) := by
  have an := smooth C.root.1 q e
  obtain ⟨a,ap,force⟩ := upper an low
  obtain ⟨b,bp,grad⟩ := upper an.deriv (BranchBendOrder.lower low)
  let c := 2*‖C.B‖*a
  have cp : 0 ≤ c := by unfold c; positivity
  have gp := gap_pos C.root.1
  have sp := slope_pos C.live C.root.1
  have rp : 0 ≤ rate p q x := by unfold rate; positivity
  refine ⟨b*c + rate p q x*c^2,?_⟩
  filter_upwards [force,grad,Metric.closedBall_mem_nhds 0 (positive C.root.1 M),
    Metric.closedBall_mem_nhds 0 (by norm_num : (0:ℝ) < 1)] with t f g near small
  have h : |t| ≤ radius p x M := by simpa [Real.norm_eq_abs] using near
  have u : |t| ≤ 1 := by simpa [Real.norm_eq_abs] using small
  have bend : ‖offset C t‖ ≤ c*|t|^(d+1) :=
    (bound C h).trans ((mul_le_mul_of_nonneg_left f (by positivity :
      (0:ℝ) ≤ 2*‖C.B‖)).trans_eq (by unfold c; ring))
  rw [Real.norm_eq_abs]
  apply (discrepancy C h).trans
  apply (add_le_add (mul_le_mul g bend (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bend 2) rp)).trans
  rw [show 2*d+1 = d+(d+1) by omega,pow_add |t| d (d+1)]
  have sub := mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) d) u
  rw [← pow_succ] at sub
  linarith only [mul_le_mul_of_nonneg_left sub
    (show 0 ≤ rate p q x*c^2*|t|^(d+1) by positivity)]

theorem transfer (low : Quiet (transverse p q x e) (d+1)) (hk : k ≤ 2*d) :
    iteratedDeriv k (residual C) 0 = iteratedDeriv k (curve p q x e) 0 := by
  have mem := axis_mem C (t := 0) (abs_le.mp (by
    rw [abs_zero]
    exact (positive C.root.1 M).le))
  obtain ⟨_,h⟩ := loss C low
  exact agree (BranchCuspSmooth.scalar C mem) (scalar C.root.1 q e) h (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendTransfer
