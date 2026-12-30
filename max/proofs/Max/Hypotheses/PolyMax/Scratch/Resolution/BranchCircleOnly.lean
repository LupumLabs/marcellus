import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleIsolated
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCone

/-! # Uniform isolated count through a moving source circle

The joint inverse chart makes the height of all nearby equilibria
injective even if the height direction is tilted slightly. Since every
isolated equilibrium of concyclic sources lies in the source plane,
moving sites and strengths within this class can give at most one
isolated equilibrium here. No sign or regularity test is needed for
the moving data.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOnly

open Electrostatics BranchCircleInverse BranchCirclePath BranchCircleCone BranchChart
open Filter Metric Set Topology
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}
  (C : BranchChartLine.Param p q x e L M)

include C

theorem chord : ∃ ρ > 0, ∀ a ∈ ball (p,q) ρ, ∀ v ∈ ball e ρ,
    InjOn (height x v) (roots a x ρ) := by
  obtain ⟨H⟩ := exists_chart C
  obtain ⟨K,S,mem,lip⟩ := ((BranchCirclePath.smooth H).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ω)).exists_lipschitzOnWith
  obtain ⟨δ,dp,src⟩ := nhds_basis_closedBall.mem_iff.mp (H.P.open_source.mem_nhds H.src)
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp mem
  let ρ := min δ (min r ((K:ℝ)+1)⁻¹)
  have pos : 0 < ρ := by unfold ρ; positivity
  have sd : ρ ≤ δ := min_le_left ..
  have sr : ρ ≤ r := le_trans (min_le_right ..) (min_le_left ..)
  have sk : ρ ≤ ((K:ℝ)+1)⁻¹ := le_trans (min_le_right ..) (min_le_right ..)
  refine ⟨ρ,pos,?_⟩
  intro a ha v hv
  have near := (mem_ball.mp ha).le
  have chart (y : Space) (hy : y ∈ roots a x ρ) :
      (a,height x e y) ∈ S ∧ path H (a,height x e y) = y := by
    constructor
    · apply sub
      rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero]
      exact (max_le near ((norm_height x y C.axis.1).trans hy.1)).trans sr
    refine (recover H (src ?_) hy.2.2).1
    rw [mem_closedBall,Prod.dist_eq,dist_comm y x]
    exact (max_le near hy.1).trans sd
  intro y hy z hz eq
  obtain ⟨my,py⟩ := chart y hy
  obtain ⟨mz,pz⟩ := chart z hz
  have step := lipschitzOnWith_iff_dist_le_mul.mp lip _ my _ mz
  rw [py,pz,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at step
  have proj : height x e y-height x e z = ⟪e-v,y-z⟫ := by
    unfold height at eq ⊢
    rw [← inner_sub_right,sub_sub_sub_cancel_right,inner_sub_left]
    rw [← sub_eq_zero,← inner_sub_right,sub_sub_sub_cancel_right] at eq
    rw [eq,sub_zero]
  rw [proj] at step
  have small : (K:ℝ)*‖e-v‖ < 1 := by
    have dist : ‖e-v‖ < ((K:ℝ)+1)⁻¹ := by
      rw [← dist_eq_norm,dist_comm]
      exact (mem_ball.mp hv).trans_le sk
    rw [← one_div,lt_div_iff₀ (by positivity)] at dist
    nlinarith [norm_nonneg (e-v)]
  by_contra ne
  have upper := step.trans (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm _ _) (by positivity))
  rw [← mul_assoc,← dist_eq_norm] at upper
  exact (not_lt.mpr upper) (mul_lt_of_lt_one_left (dist_pos.mpr ne) small)

theorem isolated : ∃ ρ > 0, ∀ a ∈ ball (p,q) ρ, ∀ v ∈ ball e ρ,
    ∀ c R, BranchCircleSites.Ring a.1 c v R →
      {y | dist x y ≤ ρ ∧ y ∈ isolatedLocus a.1 a.2}.Subsingleton := by
  obtain ⟨ρ,pos,inj⟩ := chord C
  refine ⟨ρ,pos,?_⟩
  intro a ha v hv c R ring y hy z hz
  apply inj a ha v hv ⟨hy.1,hy.2.1⟩ ⟨hz.1,hz.2.1⟩
  have py := BranchCircleIsolated.plane ring hy.2
  have pz := BranchCircleIsolated.plane ring hz.2
  unfold height
  rw [← sub_sub_sub_cancel_right y x c,← sub_sub_sub_cancel_right z x c,
    inner_sub_right v (y-c),inner_sub_right v (z-c),py,pz]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOnly
