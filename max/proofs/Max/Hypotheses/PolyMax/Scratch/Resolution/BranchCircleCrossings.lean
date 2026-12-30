import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSigns

/-! # Alternating signs force three physical roots in the prescribed ball

Use the same real chart for all four signs, the intermediate values
between them and the small changes of the data that preserve them.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCrossings

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse BranchCirclePath
open BranchCircleSigns BranchCircleCone BranchChart Filter Metric Set Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {C : BranchCircleChart.Chart 0} (H : Chart C)

structure Good (ρ : ℝ) (a : Data 4) (t : ℝ) : Prop where
  continuous : ContinuousAt (response H) (a,t)
  physical : response H (a,t) = 0 →
    path H (a,t) ∈ roots a 0 ρ ∧ height 0 e (path H (a,t)) = t

theorem chart {ρ : ℝ} (pos : 0 < ρ) :
    ∀ᶠ w : Data 4 × ℝ in 𝓝 (reference,0), Good H ρ w.1 w.2 := by
  have c := (BranchCirclePath.smooth H).continuousAt
  have near : ∀ᶠ w in 𝓝 (reference,(0:ℝ)), dist 0 (path H w) < ρ :=
    (continuousAt_const.dist c).eventually (gt_mem_nhds (by rwa [BranchCirclePath.center,
      dist_self]))
  have off : ∀ᶠ w in 𝓝 (reference,(0:ℝ)), ∀ i, path H w ≠ w.1.1 i := by
    refine eventually_all.mpr fun i => ?_
    have cont : Continuous (fun w : Data 4 × ℝ => w.1.1 i) := by fun_prop
    exact (c.ne_iff_eventually_ne cont.continuousAt).mp
      (by rw [BranchCirclePath.center]; exact C.root.1 i)
  have tgt : ∀ᶠ w in 𝓝 (reference,(0:ℝ)), (w.1,w.2 • e) ∈ H.P.target := by
    have line : Continuous (fun w : Data 4 × ℝ => (w.1,w.2 • e)) := by fun_prop
    apply line.continuousAt.eventually
    apply H.P.open_target.mem_nhds
    change (reference,(0:ℝ) • e) ∈ H.P.target
    rw [zero_smul]
    exact (show H.P (reference,0) = (reference,0) by
      rw [H.coe]; exact BranchCircleInverse.center C) ▸ H.P.map_source H.src
  filter_upwards [near,off,tgt,lifted H,(analytic H).eventually (by simp)]
    with w lo far hw he sm
  refine ⟨sm.continuousAt,?_⟩
  intro zero
  rw [zero,zero_smul] at he
  refine ⟨⟨lo.le,far,he⟩,?_⟩
  have hit := H.P.right_inv hw
  rw [H.coe,forward,BranchChartMap.coord] at hit
  obtain ⟨left,right⟩ := Prod.mk.inj hit
  rw [left] at right
  change height 0 e (path H w) • e + C.B (field w.1.1 w.1.2 (path H w)) =
    w.2 • e at right
  rw [he,map_zero,add_zero] at right
  exact smul_left_injective ℝ (norm_ne_zero_iff.mp (by rw [frame.unit]; norm_num)) right

theorem lower {a : Data 4} {ρ h : ℝ} (pos : 0 < h)
    (good : ∀ t ∈ Icc (-h) h, Good H ρ a t)
    (alt : Alternate (fun t => response H (a,t)) h) :
    3 ≤ (roots a 0 ρ).encard := by
  let f := fun t => response H (a,t)
  have ct : ContinuousOn f (Icc (-h) h) := by
    intro t ht
    exact ((good _ ht).continuous.comp (f := fun t => (a,t))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' (by linarith : -h ≤ -(h/2))
    (ct.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨alt.2.1,alt.1⟩
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo (by linarith : -(h/2) ≤ h/2)
    (ct.mono (Icc_subset_Icc (by linarith) (by linarith))) ⟨alt.2.1,alt.2.2.1⟩
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo' (by linarith : h/2 ≤ h)
    (ct.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨alt.2.2.2,alt.2.2.1⟩
  obtain ⟨mx,sx⟩ := (good x ⟨hx.1.le,by linarith [hx.2]⟩).physical ex
  obtain ⟨my,sy⟩ := (good y ⟨by linarith [hy.1],by linarith [hy.2]⟩).physical ey
  obtain ⟨mz,sz⟩ := (good z ⟨by linarith [hz.1],hz.2.le⟩).physical ez
  have xy := hx.2.trans hy.1
  have yz := hy.2.trans hz.1
  have sub : {path H (a,x),path H (a,y),path H (a,z)} ⊆ roots a 0 ρ := by
    exact insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz))
  refine le_trans (le_of_eq (encard_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩).symm)
    (encard_mono sub)
  · exact fun eq => xy.ne (sx.symm.trans ((congrArg _ eq).trans sy))
  · exact fun eq => (xy.trans yz).ne (sx.symm.trans ((congrArg _ eq).trans sz))
  exact fun eq => yz.ne (sy.symm.trans ((congrArg _ eq).trans sz))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCrossings
