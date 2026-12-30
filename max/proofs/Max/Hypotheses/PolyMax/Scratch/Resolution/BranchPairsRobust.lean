import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDebit
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsCount

/-! # A guaranteed radius under unrestricted perturbation of every label

The full physical input ball of radius c·2h(t h²)^m preserves exactly
2m+1 equilibria on the fixed spatial ball. Every root stays within εh
of the prescribed location. The control ball is fixed before ε and
the positive coefficient c is fixed before t and h.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRobust

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchPairsScale BranchPairsCount BranchPairsPattern BranchCircleInverse
open BranchCirclePath Metric Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {R K : ℝ}

theorem nested (u : Idx m → Space) (rp : 0 < R) (c : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, ball (data u w) (c*size m w.1 w.2) ⊆ ball (base u) R := by
  have cont : Continuous (fun w : ℝ × ℝ => c*size m w.1 w.2) := by unfold size; fun_prop
  have lt : ∀ᶠ w : ℝ × ℝ in 𝓝 0, c*size m w.1 w.2 < R/2 :=
    cont.continuousAt.eventually (gt_mem_nhds (by simpa [size] using half_pos rp))
  filter_upwards [lt,(close u).eventually (ball_mem_nhds (base u) (half_pos rp))]
    with w lo near a ha
  exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ (data u w) _) (by
    linarith only [lo,mem_ball.mp ha,mem_ball.mp near]))

def Stable (u : Idx m → Space) (R ε c : ℝ) (w : ℝ × ℝ) : Prop :=
  ∀ a ∈ ball (data u w) (c*size m w.1 w.2), Exact a R w.2 ε

theorem robust (good : Good u) (box : BranchPairsControl.Box D R K)
    (rp : 0 < R) (kp : 0 < K) (ε : ℝ) (ep : 0 < ε) (small : ε < 1) :
    ∃ c > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → Stable u R ε c w := by
  have half : ε/2 < 1 := by linarith
  obtain ⟨b,bp,margin⟩ := BranchPairsMargin.uniform m (half_pos ep) half
  let η := min b (ε/4)
  have eta : 0 < η := lt_min bp (by positivity)
  refine ⟨η/K,div_pos eta kp,?_⟩
  have fit : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.2*(2*(m:ℝ)+1) < R :=
    (continuousAt_snd.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using rp))
  have tiny : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.1 < 1 ∧ w.2 < 1 :=
    (continuousAt_fst.eventually (gt_mem_nhds zero_lt_one)).and
      (continuousAt_snd.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [margin,box.rise,nested u rp (η/K),fit,tiny,
    (close u).eventually (ball_mem_nhds (base u) rp)] with w test rise sub sh sm inB tp hp a ha
  obtain ⟨window,err⟩ := BranchPairsDebit.transfer D good box kp tp hp sm.1.le sm.2.le
    eta (min_le_right ..) small inB (sub ha) (rise tp) (mem_ball.mp ha)
  refine tight D hp ep small sh box.src (sub ha) window (test tp hp _ ?_)
  intro y hy
  exact (err y (abs_le.mp (hy.trans sh.le))).trans_le (mul_le_mul_of_nonneg_right
    (min_le_left ..) (BranchPairsMargin.positive m tp hp).le)

theorem common (mp : 0 < m) (good : Good u) :
    ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c > 0,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → Stable u R ε c w := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨D⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨R,rp,K,kp,box⟩ := BranchPairsControl.common D good
  exact ⟨R,rp,robust D good box rp kp⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRobust
