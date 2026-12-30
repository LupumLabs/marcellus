import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsShift

/-! # Clearing the collision ball at matching input cost

The shift moves one physical site and no charge. Its direction and
size coefficient are independent of the two small parameters. An
open ball around the shifted input has no equilibria at all within
the requested multiple of h, even without a regularity hypothesis.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsClear

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchCircleCone BranchPairsScale BranchPairsKick
open BranchPairsShift Filter Metric Topology Set

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {A B r : ℝ}

theorem within (u : Idx m → Space) (w : ℝ × ℝ) (sp : 0 < B*size m w.1 w.2) :
    ball (displaced u B w) (r*(B*size m w.1 w.2)) ⊆
      ball (data u w) (((r+‖kick m‖)*B)*size m w.1 w.2) := by
  rw [mul_assoc (r+‖kick m‖)]
  exact move _ sp

theorem away (mp : 0 < m) (good : Good u) (A : ℝ) :
    ∃ B > 0, ∃ r > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∀ b ∈ ball (displaced u B w) (r*(B*size m w.1 w.2)), roots b 0 (A*w.2) = ∅ := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨D⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨B,bp,r,rp,all⟩ := shifted D mp good A
  obtain ⟨R,pos,src⟩ := nhds_basis_closedBall.mem_iff.mp (D.P.open_source.mem_nhds D.src)
  have small : ∀ᶠ w : ℝ × ℝ in 𝓝 0, A*w.2 < R :=
    (continuousAt_const.mul continuousAt_snd).eventually (gt_mem_nhds
      (show A*(0:ℝ × ℝ).2 < R by simpa using pos))
  refine ⟨B,bp,r,rp,?_⟩
  filter_upwards [all,small,BranchPairsRobust.nested u pos ((r+‖kick m‖)*B)]
    with w test sh near tp hp b hb
  have sp := mul_pos bp (BranchPairsMargin.positive m tp hp)
  have nb : b ∈ ball (base u) R := near (within u w sp hb)
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have inside : (b,x) ∈ D.P.source := by
    apply src
    rw [mem_closedBall,Prod.dist_eq,dist_comm x]
    exact max_le (mem_ball.mp nb).le (hx.1.trans sh.le)
  have height := (BranchChart.norm_height 0 x C.axis.1).trans hx.1
  exact test tp hp b hb _ height (recover D inside hx.2.2).2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsClear
