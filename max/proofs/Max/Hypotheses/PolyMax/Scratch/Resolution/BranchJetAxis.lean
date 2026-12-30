import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRing

/-! # The reduced scalar on a certified physical inverse chart

Every transverse chart with exponents L=M=0 has the same central line
on [−2⁻²⁰,2⁻²⁰]. In the balanced case its residual vanishes on this
whole interval. For positive ε arbitrarily close to zero, the central
root is regular and the derivative of the residual is exactly 2ε.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetAxis

open Electrostatics SplitScale BranchChart BranchChartMap BranchChartLine
open BranchJetRing Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ε t : ℝ}

abbrev Chart (ε : ℝ) := Param p (q ε) 0 e 0 0
def width : ℝ := 1/2^20

theorem chart (lo : 0 ≤ ε) (hi : ε ≤ 1/4) : Nonempty (Chart ε) :=
  obtain_param ⟨0,active hi 0⟩ (root ε) (axis ε) (strong lo hi) le_rfl

theorem width_pos : 0 < width := by norm_num [width]

theorem exact_width : radius p 0 0 = width := by
  norm_num [radius,reach,clearance,width]

theorem point (C : Chart ε) (ht : |t| ≤ width) : path C t = t • e := by
  have src : t • e ∈ C.P.source := by
    rw [C.source,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,unit_e,mul_one]
    exact ht.trans_lt (by norm_num [width,reach,clearance])
  have same : C.P (t • e) = t • e := by
    rw [C.coe,BranchChartMap.coord,height,sub_zero,real_inner_smul_right,
      real_inner_self_eq_norm_sq,unit_e,axial,map_smul,C.inv.zero]
    simp
  rw [path,← same,C.P.left_inv src,same]

theorem reduced (C : Chart ε) (ht : |t| ≤ width) :
    residual C t = 2*ε*t/R t^3 := by
  rw [BranchChartLine.residual,point C ht,axial,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit_e]
  ring

theorem surface (C : Chart 0) (ht : |t| ≤ width) :
    Equilibrium p (q 0) (path C t) ∧ residual C t = 0 := by
  rw [reduced C ht,point C ht]
  exact ⟨⟨away t,by simp [axial]⟩,by simp⟩

theorem slope (C : Chart ε) : HasDerivAt (residual C) (2*ε) 0 := by
  have d : HasDerivAt (fun t : ℝ => 2*ε*t) (2*ε) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (2*ε)
  have dr : DifferentiableAt ℝ (fun t : ℝ => R t ^ 3) 0 := by
    unfold R
    fun_prop (disch := norm_num)
  have h := d.div dr.hasDerivAt (by exact pow_ne_zero _ (positive 0).ne')
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => 2*ε*t/R t^3) _ ?_
  · simpa [R] using! h
  filter_upwards [Metric.ball_mem_nhds 0 width_pos] with t ht
  exact reduced C (by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using
    (Metric.mem_ball.mp ht).le)

theorem short (C : Chart ε) (ht : |t| ≤ width) :
    |residual C t| ≤ 2 * |ε| * |t| := by
  have floor : 1 ≤ R t := by
    rw [R,Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg t]
  rw [reduced C ht,abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (positive t),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_self (by positivity) (one_le_pow₀ floor)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetAxis
