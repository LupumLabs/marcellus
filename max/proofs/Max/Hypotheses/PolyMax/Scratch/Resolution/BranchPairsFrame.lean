import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsAxis

/-! # The reference axis and the nonzero transverse derivative

At the limiting input the entire normal axis consists of equilibria.
At the center the normal lies in the derivative kernel, and the
nonzero transverse moment gives a genuine invertible height chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFrame

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsDirections BranchPairsData
open BranchPairsScale BranchPairsSource BranchArcFrame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space}

theorem distance (good : Good u) (k : Fin (N m)) : dist 0 (p u 0 k) = 1 := by
  simpa [dist_zero_left] using (circle good).radius k

theorem balanced (mp : 0 < m) (good : Good u) :
    ∑ i, Electrostatics.weight (p u 0) (q 0 0) 0 i = 0 := by
  simp only [Electrostatics.weight,distance good,one_pow,div_one]
  rw [BranchPairsData.sum]
  simp [charge,BranchPairsData.initial,Finset.sum_add_distrib,total mp]

theorem reference (mp : 0 < m) (good : Good u) (z : ℝ) :
    Equilibrium (p u 0) (q 0 0) (z • Z) := by
  refine ⟨BranchPairsAxis.off good le_rfl z,?_⟩
  rw [BranchPairsAxis.actual good le_rfl]
  simp [BranchPairsScale.axial,arg,BranchPairsSource.value,BranchPairsTaylor.atom,total mp]

theorem root (mp : 0 < m) (good : Good u) : Equilibrium (p u 0) (q 0 0) 0 := by
  simpa only [zero_smul] using reference mp good 0

theorem frame (good : Good u) : Frame (p u 0) 0 Z 0 0 1 := by
  refine ⟨BranchSixData.norm_Z,inner_zero_right _,?_,?_,by norm_num⟩
  · intro i
    rw [← neg_sub,inner_neg_right,(circle good).plane]
    ring
  intro i
  rw [distance good,inner_zero_left]
  ring

theorem response (mp : 0 < m) (good : Good u) :
    ⟪X, fderiv ℝ (field (p u 0) (q 0 0)) 0 X⟫ =
      -6 * ∑ i, source 0 i * (u i 0)^2 := by
  rw [BranchArcKernel.formula (root mp good) (balanced mp good),
    real_inner_smul_right,inner_sum,BranchPairsData.sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [real_inner_smul_right,Electrostatics.weight,BranchArcKernel.rate,
    fst,snd,charge,BranchPairsData.initial,one_smul,one_pow,zero_mul,one_mul,
    zero_sub,neg_neg,inner_neg_right]
  simp [X,BranchCircleData.u,EuclideanSpace.inner_single_left,good.unit]
  ring

theorem strong (mp : 0 < m) (good : Good u) :
    fderiv ℝ (field (p u 0) (q 0 0)) 0 ≠ 0 := by
  intro eq
  have e := response mp good
  rw [eq,_root_.zero_apply,inner_zero_right] at e
  exact mul_ne_zero (by norm_num) good.strong e.symm

theorem chart (mp : 0 < m) (good : Good u) :
    ∃ L, Nonempty (BranchChartLine.Param (p u 0) (q 0 0) 0 Z L L) :=
  BranchArcChart.chart (root mp good) ⟨0,live _⟩ BranchSixData.norm_Z
    (BranchArcKernel.tangent (frame good) (root mp good) (balanced mp good)) (strong mp good)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFrame
