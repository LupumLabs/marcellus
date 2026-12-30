import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendTransfer
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendNewton

/-! # The first corrected scalar coefficient on a bent branch

Vanishing of the transverse line restriction through degree d gives
the corrected equation through degree 2d+1. This includes the first
order at which the true reduced field can leave the straight axial
projection. The entire correction uses straight observations only.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCorrected

open Electrostatics SplitScale BranchBendForce BranchChartLine
open BranchBendCompare BranchBendNewton BranchBendOrder HeightAdaptiveAxial Filter Topology
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M d k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} (C : Param p q x e L M)

theorem analytic : AnalyticAt ℝ (corrected C) 0 := by
  have an := smooth C.root.1 q e
  have a : ContDiffAt ℝ ω (deriv (transverse p q x e)) 0 := an.deriv.contDiffAt
  have b : ContDiffAt ℝ ω (fun t => C.B (transverse p q x e t)) 0 :=
    C.B.contDiff.contDiffAt.comp 0 an.contDiffAt
  exact (scalar C.root.1 q e).fun_sub (a.inner ℝ b).analyticAt

theorem loss (low : Quiet (transverse p q x e) (d+1)) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ‖residual C t - corrected C t‖ ≤ A*|t|^(2*d+2) := by
  have an := smooth C.root.1 q e
  obtain ⟨a,ap,force⟩ := upper an low
  obtain ⟨b,bp,grad⟩ := upper an.deriv (BranchBendOrder.lower low)
  let c := 2*‖C.B‖*a
  have cp : 0 ≤ c := by unfold c; positivity
  have rp := BranchBendChange.nonneg C.root.1 q
  refine ⟨rate p q x*c*(c+9*‖C.B‖*b),?_⟩
  filter_upwards [force,grad,Metric.closedBall_mem_nhds 0
    (BranchBendTransfer.positive C.root.1 M)] with t f g near
  have h : |t| ≤ radius p x M := by simpa [Real.norm_eq_abs] using near
  have bend : ‖offset C t‖ ≤ c*|t|^(d+1) :=
    (bound C h).trans ((mul_le_mul_of_nonneg_left f (by positivity :
      (0:ℝ) ≤ 2*‖C.B‖)).trans_eq (by unfold c; ring))
  rw [Real.norm_eq_abs]
  apply (BranchBendNewton.error C h).trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_left bend rp) (add_le_add bend
    (mul_le_mul_of_nonneg_left g (by positivity))) (by positivity) (by positivity)).trans_eq ?_
  rw [show 2*d+2 = (d+1)+(d+1) by omega,pow_add |t| (d+1) (d+1),pow_succ]
  ring

theorem transfer (low : Quiet (transverse p q x e) (d+1)) (hk : k ≤ 2*d+1) :
    iteratedDeriv k (residual C) 0 = iteratedDeriv k (corrected C) 0 := by
  have mem := axis_mem C (t := 0) (abs_le.mp (by
    rw [abs_zero]
    exact (BranchBendTransfer.positive C.root.1 M).le))
  obtain ⟨_,h⟩ := loss C low
  exact agree (BranchCuspSmooth.scalar C mem) (analytic C) h (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCorrected
