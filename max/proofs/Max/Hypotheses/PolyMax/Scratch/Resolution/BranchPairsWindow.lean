import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsChart

/-! # A single height interval controls all sufficiently small deformations

For each explicit array and any prescribed transverse tolerance δ,
the same interval works on an open neighborhood of unrestricted data.
The neighborhood can shrink with the array and δ. The interval is
independent of both.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsWindow

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchCircleMixed BranchPairsUniform
open Set Metric Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)

def Fixed (a : Data (N m)) (z δ : ℝ) :=
  Patch D a z ∧ 0 < vertical (response D) (2*m+1) (a,z) ∧ dist (path D (a,z)) (z • Z) < δ

def Window (a : Data (N m)) (R δ : ℝ) :=
  ∀ z ∈ Icc (-R) R, Fixed D a z δ

theorem local_data (good : Good u) :
    ∀ᶠ w : W in 𝓝 0, 0 < w.1.1 → ∀ δ > 0,
      ∀ᶠ b in 𝓝 (data u w.1,w.2), Fixed D b.1 b.2 δ := by
  have lim : Tendsto (fun w : W => (data u w.1,w.2)) (𝓝 0) (𝓝 (base u,0)) :=
    ((close u).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  filter_upwards [lim.eventually (eventually_eventually_nhds.mpr (near D)),
    BranchPairsRise.fixed m] with w loc rise tp δ dp
  have patch : Patch D (data u w.1) w.2 := loc.self_of_nhds
  have line : Tendsto (fun z : ℝ => (data u w.1,z)) (𝓝 w.2) (𝓝 (data u w.1,w.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : (fun z => response D (data u w.1,z)) =ᶠ[𝓝 w.2]
      BranchPairsScale.axial m w.1.1 w.1.2 :=
    (line.eventually loc).mono fun _ h => (explicit D good tp.le h).2
  have grow : 0 < vertical (response D) (2*m+1) (data u w.1,w.2) := by
    rw [value patch.smooth,eq.iteratedDeriv_eq]
    exact lt_trans (by positivity) (rise tp)
  have c : ContinuousAt (fun b : Data (N m) × ℝ => dist (path D b) (b.2 • Z))
      (data u w.1,w.2) := patch.continuous.dist (continuousAt_snd.smul continuousAt_const)
  have hit := (explicit D good tp.le patch).1
  filter_upwards [loc,(regular patch.smooth (2*m+1)).continuousAt.eventually (lt_mem_nhds grow),
    c.eventually (gt_mem_nhds (by simpa only [hit,dist_self] using dp))] with b p r s
  exact ⟨p,r,s⟩

theorem common (good : Good u) :
    ∃ R > 0, closedBall (base u,0) R ⊆ D.P.source ∧
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → ∀ δ > 0,
        ∀ᶠ a in 𝓝 (data u w), a ∈ ball (base u) R ∧ Window D a R δ := by
  obtain ⟨r,rp,localH⟩ := Metric.eventually_nhds_iff.mp (local_data D good)
  obtain ⟨s,sp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (D.P.open_source.mem_nhds D.src)
  let R := min s (r/2)
  have pos : 0 < R := lt_min sp (half_pos rp)
  refine ⟨R,pos,(closedBall_subset_closedBall (min_le_left ..)).trans sub,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ × ℝ) rp,(close u).eventually
    (ball_mem_nhds (base u) pos)] with w nearw here tp δ dp
  refine (isOpen_ball.eventually_mem here).and ?_
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro z hz
  apply localH (y := (w,z)) _ tp δ dp
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨nearw,?_⟩
  change dist z (0:ℝ) < r
  rw [Real.dist_eq,sub_zero]
  exact (abs_le.mpr hz).trans_lt ((min_le_right ..).trans_lt (half_lt_self rp))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsWindow
