import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsBlowup
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsKick
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRobust

/-! # A matching physical perturbation which removes the collision

A single normal motion of one site moves the reduced field by more
than its full size on any fixed multiple of the collision scale.
There is slack in the direction as well, giving a full open input
ball of the same order, with no equilibrium in the smaller region.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsShift

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchPairsScale BranchPairsKick
open Filter Metric Topology Set

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {A r s : ℝ}

def displaced (u : Idx m → Space) (B : ℝ) (w : ℝ × ℝ) :=
  data u w + (B*size m w.1 w.2) • kick m

theorem region {a : Data (N m)} {b : Data (N m)} (sp : 0 < s)
    (near : b ∈ ball (a + s • kick m) (r*s)) :
    ∃ d ∈ ball (kick m) r, a+s • d = b := by
  refine ⟨kick m + s⁻¹ • (b-(a+s • kick m)),?_,?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos sp,inv_mul_lt_iff₀ sp,← dist_eq_norm,mul_comm s r]
    exact near
  rw [smul_add,smul_inv_smul₀ sp.ne']
  abel

theorem move (a : Data (N m)) (sp : 0 < s) :
    ball (a + s • kick m) (r*s) ⊆ ball a ((r+‖kick m‖)*s) := by
  intro b near
  have d : dist (a+s • kick m) a = s * ‖kick m‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos sp]
  apply mem_ball.mpr
  linarith only [mem_ball.mp near,d,dist_triangle b (a+s • kick m) a]

theorem shifted (mp : 0 < m) (good : Good u) (A : ℝ) :
    ∃ B > 0, ∃ r > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∀ b ∈ ball (displaced u B w) (r*(B*size m w.1 w.2)),
        ∀ z : ℝ, |z| ≤ A*w.2 → response D (b,z) ≠ 0 := by
  obtain ⟨M,pos,all⟩ := BranchPairsBlowup.uniform m A
  obtain ⟨r,W⟩ := BranchPairsKick.uniform D mp good
  let B := 2*M
  have bp : 0 < B := by unfold B; positivity
  have near : ∀ᶠ w : BranchPairsUniform.W in 𝓝 0, Patch D (data u w.1) w.2 := by
    have lim : Tendsto (fun w : BranchPairsUniform.W => (data u w.1,w.2)) (𝓝 0) (𝓝 (base u,0)) :=
      ((close u).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
    exact lim.eventually (BranchPairsChart.near D)
  obtain ⟨d,dp,patch⟩ := Metric.eventually_nhds_iff.mp near
  have low : ∀ᶠ w : ℝ × ℝ in 𝓝 0, A*w.2 < min d r :=
    (continuousAt_const.mul continuousAt_snd).eventually (gt_mem_nhds
      (show A*(0:ℝ × ℝ).2 < min d r by simpa using lt_min dp W.pos))
  refine ⟨B,bp,r,W.pos,?_⟩
  filter_upwards [all,ball_mem_nhds (0:ℝ × ℝ) dp,low,
    (close u).eventually (ball_mem_nhds (base u) W.pos),
    BranchPairsRobust.nested u W.pos ((r+‖kick m‖)*B)] with w bound hw sh old sub tp hp b hb z hz
  have sp := mul_pos bp (BranchPairsMargin.positive m tp hp)
  obtain ⟨v,hv,eq⟩ := region sp hb
  have small := lt_min_iff.mp (hz.trans_lt sh)
  have ok := patch (y := (w,z)) (by
    change dist (w,z) ((0:ℝ × ℝ),(0:ℝ)) < d
    rw [Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt hw small.1)
  have inside : b ∈ ball (base u) r := sub (by rw [mul_assoc]; exact move _ sp hb)
  rw [← eq] at inside
  have lo := BranchCircleWindow.lower W old inside hv (abs_lt.mp small.2)
  change |B*size m w.1 w.2| * (1/2) ≤ |response D (_,z)-response D (_,z)| at lo
  intro zero
  rw [eq,zero,zero_sub,abs_neg,(explicit D good tp.le ok).2,abs_of_pos sp] at lo
  unfold B at lo
  linarith only [bound tp hp z hz,lo]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsShift
