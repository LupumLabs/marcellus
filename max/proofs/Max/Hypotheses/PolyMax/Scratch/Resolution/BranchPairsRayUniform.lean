import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWall
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDrop

/-! # An open physical input ball with a common confinement estimate

Choose the slab radius, perturbation coefficient and field bound
before either scale parameter. Arbitrary motions of all sites and
strengths within the stated input ball are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayUniform

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsRayJet BranchPairsRayFaces BranchPairsRayRegion BranchPairsRayWall
open BranchPairsScale (size)
open Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space}

theorem off (good : Good u) :
    ∀ᶠ w : Joint (N m) in 𝓝 (base u,0), ∀ i, w.2 ≠ w.1.1 i := by
  refine eventually_all.mpr fun i => ?_
  have pos : (0:Space) ≠ p u 0 i := dist_pos.mp (by rw [BranchPairsFrame.distance good]; norm_num)
  have ct : Continuous (fun w : Joint (N m) => w.1.1 i) := by fun_prop
  exact (continuousAt_snd.ne_iff_eventually_ne ct.continuousAt).mp pos

theorem common (mp : 0 < m) (good : Good u) :
    ∃ r > 0, ∃ c > 0, ∃ K > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∀ a ∈ ball (data u w) (c*size m w.1 w.2), Wall a w.2 r (K*size m w.1 w.2) := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨s,sp,jet⟩ := uniform C
  obtain ⟨d,dp,safe⟩ := Metric.eventually_nhds_iff.mp (off good)
  obtain ⟨δ,ep,low⟩ := both mp
  obtain ⟨M,mp',high⟩ := BranchPairsBlowup.uniform m (2*(m:ℝ)+1)
  let K := width C M δ
  let r := min s d / 2
  have cp := positive C
  let c := δ/(8*cost C)
  have small : 0 < c := by unfold c; positivity
  have rp : 0 < r := by unfold r; positivity
  have rs : r < s := (half_lt_self (lt_min sp dp)).trans_le (min_le_left ..)
  have rd : r < d := (half_lt_self (lt_min sp dp)).trans_le (min_le_right ..)
  have room : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (2*(m:ℝ)+2)*w.2 < r :=
    (continuousAt_const.mul continuousAt_snd).eventually
      (gt_mem_nhds (show (2*(m:ℝ)+2)*(0:ℝ × ℝ).2 < r by simpa using rp))
  refine ⟨r,rp,c,small,K,by unfold K width; positivity,?_⟩
  filter_upwards [low,high,room,BranchPairsDrop.slack mp K,
    BranchPairsRobust.nested u rp c] with w faces upper fit thin sub tp hp a ha
  have near := sub ha
  have old := sub (mem_ball_self (mul_pos small (BranchPairsMargin.positive m tp hp)))
  have radial (y) (hy : y ∈ region m w.2 r) : ‖y‖ ≤ r := by
    simpa only [mem_closedBall,dist_zero_right] using hy.1
  refine make C mp good hp tp ep ?_ ?_ ?_ (faces tp hp) (upper tp hp)
    (thin tp hp).1 fit
  · intro y hy
    apply safe (y := (a,y))
    rw [Prod.dist_eq]
    exact max_lt ((mem_ball.mp near).trans rd)
      (by rw [dist_zero_right]; exact (radial y hy).trans_lt rd)
  · refine (mul_le_mul_of_nonneg_left (mem_ball.mp ha).le cp.le).trans_eq ?_
    unfold c
    field_simp
  intro y hy
  exact jet _ (ball_subset_ball rs.le near) _ (ball_subset_ball rs.le old)
    y ((radial y hy).trans_lt rs)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayUniform
