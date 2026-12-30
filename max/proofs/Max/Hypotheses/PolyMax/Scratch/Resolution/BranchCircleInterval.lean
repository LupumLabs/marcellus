import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCorrection

/-! # A full height interval of equilibria for every nearby balanced input

The choice of a point from its three distance ratios gives existence.
The independent inverse chart for the field gives continuity along
the interval and recovers every nearby equilibrium on that path.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInterval

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse BranchCirclePath
open BranchCircleCorrection BranchCircleCone BranchChart Filter Metric Set Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Balanced := BranchCircleBalanced.Balanced

variable {C : BranchCircleChart.Chart 0} (H : Chart C)

def sectionAt (a : Data 4) (t : ℝ) := path H (a,t)

structure Trace (ρ : ℝ) (a : Data 4) (t : ℝ) : Prop where
  root : sectionAt H a t ∈ roots a 0 ρ
  level : height 0 e (sectionAt H a t) = t
  smooth : ContinuousAt (sectionAt H a) t

theorem interval {ρ : ℝ} (pos : 0 < ρ) :
    ∀ᶠ w : State × ℝ in 𝓝 (initial,0), Balanced w.1.1 w.1.2 → Trace H ρ w.1.1 w.2 := by
  obtain ⟨G,base,cg,hit⟩ := curve
  have src : ∀ᶠ w : State × ℝ in 𝓝 (initial,0), (w.1.1,G w) ∈ H.P.source := by
    apply (continuousAt_fst.fst.prodMk_nhds cg).eventually
    rw [base]
    exact H.P.open_source.mem_nhds H.src
  have close : ∀ᶠ w in 𝓝 (initial,(0:ℝ)), dist 0 (G w) < ρ :=
    (continuousAt_const.dist cg).eventually (gt_mem_nhds (by rwa [base,dist_self]))
  have tgt : ∀ᶠ w : State × ℝ in 𝓝 (initial,0), (w.1.1,w.2 • e) ∈ H.P.target := by
    have ct : Continuous (fun w : State × ℝ => (w.1.1,w.2 • e)) := by fun_prop
    apply ct.continuousAt.eventually
    apply H.P.open_target.mem_nhds
    change (reference,(0:ℝ) • e) ∈ H.P.target
    rw [zero_smul]
    exact (show H.P (reference,0) = (reference,0) by
      rw [H.coe]; exact BranchCircleInverse.center C) ▸ H.P.map_source H.src
  filter_upwards [hit,src,close,tgt] with w hw hy near hz h
  obtain ⟨eq,lev⟩ := hw h
  have atHeight : height 0 e (G w) = w.2 := by rwa [height,sub_zero]
  have back := (recover H hy eq.2).1
  rw [atHeight] at back
  refine ⟨?_,?_,?_⟩
  · unfold sectionAt
    rw [back]
    exact ⟨near.le,eq⟩
  · unfold sectionAt
    rwa [back]
  have ct : Continuous (fun t : ℝ => (w.1.1,t • e)) := by fun_prop
  exact ((H.P.symm.continuousAt hz).comp (f := fun t => (w.1.1,t • e))
    ct.continuousAt).snd

theorem many {ρ s : ℝ} {a : Data 4} (sp : 0 < s)
    (h : ∀ t ∈ Ioo (-s) s, Trace H ρ a t) : (roots a 0 ρ).Infinite := by
  have inj : InjOn (sectionAt H a) (Ioo (-s) s) :=
    (show LeftInvOn (height 0 e) (sectionAt H a) (Ioo (-s) s) from
      fun t ht => (h t ht).level).injOn
  exact infinite_of_injOn_mapsTo inj (fun t ht => (h t ht).root) (Ioo_infinite (by linarith))

theorem crowded {ρ s : ℝ} {a : Data 4} {z : Space}
    (h : ∀ t ∈ Ioo (-s) s, Trace H ρ a t)
    (src : (a,z) ∈ H.P.source) (close : dist 0 z < s) :
    z ∉ isolatedLocus a.1 a.2 := by
  intro iso
  let t := height 0 e z
  have ht : t ∈ Ioo (-s) s := abs_lt.mp ((norm_height 0 z frame.unit).trans_lt close)
  have back : sectionAt H a t = z := (recover H src iso.1.2).1
  have lim : Tendsto (sectionAt H a) (𝓝 t) (𝓝 z) := by
    rw [← back]
    exact (h t ht).smooth
  obtain ⟨u,⟨eq,hu⟩,ne⟩ := ((((lim.eventually iso.2).and
    (isOpen_Ioo.eventually_mem ht)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)).and self_mem_nhdsWithin).exists
  have l := (h u hu).level
  rw [eq (h u hu).root.2] at l
  exact ne l.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInterval
