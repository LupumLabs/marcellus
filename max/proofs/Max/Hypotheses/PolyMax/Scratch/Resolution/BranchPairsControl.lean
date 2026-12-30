import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsWindow

/-! # Joint Lipschitz control with the highest derivative included

The inverse path, the reduced response and its (2m+1)-st derivative
are controlled by one constant on the same box in the physical input
and height. The fixed interval is chosen before the parameters.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsControl

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchCircleMixed BranchPairsUniform
open Set Metric Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)

def jet (w : Data (N m) × ℝ) :=
  (path D w,response D w,vertical (response D) (2*m+1) w)

theorem slope (good : Good u) :
    ∀ᶠ w : W in 𝓝 0, 0 < w.1.1 →
      w.1.1^m < vertical (response D) (2*m+1) (data u w.1,w.2) := by
  have lim : Tendsto (fun w : W => (data u w.1,w.2)) (𝓝 0) (𝓝 (base u,0)) :=
    ((close u).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  filter_upwards [lim.eventually (near D).eventually_nhds,
    BranchPairsRise.fixed m] with w loc rise tp
  have patch : Patch D (data u w.1) w.2 := loc.self_of_nhds
  have line : Tendsto (fun z : ℝ => (data u w.1,z)) (𝓝 w.2) (𝓝 (data u w.1,w.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : (fun z => response D (data u w.1,z)) =ᶠ[𝓝 w.2]
      BranchPairsScale.axial m w.1.1 w.1.2 :=
    (line.eventually loc).mono fun _ h => (explicit D good tp.le h).2
  rw [value patch.smooth,eq.iteratedDeriv_eq]
  refine lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) ?_) (rise tp)
  exact_mod_cast Nat.factorial_pos _

structure Box (R K : ℝ) : Prop where
  src : closedBall (base u,0) R ⊆ D.P.source
  patch : ∀ a ∈ ball (base u) R, ∀ z ∈ Icc (-R) R, Patch D a z
  lip : ∀ a ∈ ball (base u) R, ∀ b ∈ ball (base u) R, ∀ z ∈ Icc (-R) R,
    dist (jet D (a,z)) (jet D (b,z)) ≤ K * dist a b
  rise : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → ∀ z ∈ Icc (-R) R,
    w.1^m < vertical (response D) (2*m+1) (data u w,z)

theorem common (good : Good u) : ∃ R > 0, ∃ K > 0, Box D R K := by
  have c : ContDiffAt ℝ ω (jet D) (base u,0) :=
    (BranchCirclePath.smooth D).prodMk ((analytic D).prodMk (regular (analytic D) _))
  obtain ⟨K,S,mem,lip⟩ := (c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)).exists_lipschitzOnWith
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem mem (near D))
  obtain ⟨s,sp,src⟩ := nhds_basis_closedBall.mem_iff.mp (D.P.open_source.mem_nhds D.src)
  obtain ⟨d,dp,fixed⟩ := nhds_basis_closedBall.mem_iff.mp (slope D good)
  let R := min (min r s) d
  have rr : R ≤ r := (min_le_left ..).trans (min_le_left ..)
  have rs : R ≤ s := (min_le_left ..).trans (min_le_right ..)
  have rd : R ≤ d := min_le_right ..
  have keep (a) (ha : a ∈ ball (base u) R) (z) (hz : z ∈ Icc (-R) R) :
      (a,z) ∈ S ∧ Patch D a z := by
    apply sub
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero]
    exact (max_le (mem_ball.mp ha).le (abs_le.mpr hz)).trans rr
  refine ⟨R,by unfold R; positivity,(K:ℝ)+1,by positivity,
    (closedBall_subset_closedBall rs).trans src,fun a ha z hz => (keep a ha z hz).2,?_,?_⟩
  · intro a ha b hb z hz
    have step := lipschitzOnWith_iff_dist_le_mul.mp lip _ (keep a ha z hz).1 _
      (keep b hb z hz).1
    have eq : dist (a,z) (b,z) = dist a b := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    rw [eq] at step
    exact step.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) dist_nonneg)
  filter_upwards [closedBall_mem_nhds (0:ℝ × ℝ) dp] with w hw tp z hz
  apply fixed (show (w,z) ∈ closedBall (0:W) d from ?_) tp
  change dist (w,z) ((0:ℝ × ℝ),(0:ℝ)) ≤ d
  rw [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_le hw ((abs_le.mpr hz).trans rd)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsControl
