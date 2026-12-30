import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCorrection

/-! # Height intervals for arbitrary transverse four-site balance

Nearby balanced inputs retain an entire interval of heights in the
same spatial chart. The ratio parameterization supplies existence.
The inverse of the field chart supplies continuity and uniqueness.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcInterval

open Electrostatics BranchCircleInverse BranchCirclePath
open BranchArcCorrection BranchCircleCone BranchChart Filter Metric Set Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Balanced := BranchCircleBalanced.Balanced

variable {L M : ℕ} {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x e : Space}
  {C : BranchChartLine.Param p q x e L M} (H : Chart C)

abbrev origin (p : Fin 4 → Space) (q : Fin 4 → ℝ) (x : Space) : State := ((p,q),x)

def sectionAt (a : Data 4) (t : ℝ) := path H (a,t)

structure Trace (ρ : ℝ) (a : Data 4) (t : ℝ) : Prop where
  root : sectionAt H a t ∈ roots a x ρ
  level : height x e (sectionAt H a t) = t
  smooth : ContinuousAt (sectionAt H a) t

theorem interval (ok : Balanced (p,q) x) {ρ : ℝ} (pos : 0 < ρ) :
    ∀ᶠ w : State × ℝ in 𝓝 ((origin p q x),0), Balanced w.1.1 w.1.2 → Trace H ρ w.1.1 w.2 := by
  obtain ⟨G,base,cg,hit⟩ := curve C ok
  have src : ∀ᶠ w : State × ℝ in 𝓝 ((origin p q x),0), (w.1.1,G w) ∈ H.P.source := by
    apply (continuousAt_fst.fst.prodMk_nhds cg).eventually
    rw [base]
    exact H.P.open_source.mem_nhds H.src
  have close : ∀ᶠ w in 𝓝 ((origin p q x),(0:ℝ)), dist x (G w) < ρ :=
    (continuousAt_const.dist cg).eventually (gt_mem_nhds (by rwa [base,dist_self]))
  have tgt : ∀ᶠ w : State × ℝ in 𝓝 ((origin p q x),0), (w.1.1,w.2 • e) ∈ H.P.target := by
    have ct : Continuous (fun w : State × ℝ => (w.1.1,w.2 • e)) := by fun_prop
    apply ct.continuousAt.eventually
    apply H.P.open_target.mem_nhds
    change ((p,q),(0:ℝ) • e) ∈ H.P.target
    rw [zero_smul]
    exact (show H.P ((p,q),x) = ((p,q),0) by
      rw [H.coe]; exact BranchCircleInverse.center C) ▸ H.P.map_source H.src
  filter_upwards [hit,src,close,tgt] with w hw hy near hz h
  obtain ⟨eq,lev⟩ := hw h
  have atHeight : height x e (G w) = w.2 := lev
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
    (h : ∀ t ∈ Ioo (-s) s, Trace H ρ a t) : (roots a x ρ).Infinite := by
  have inj : InjOn (sectionAt H a) (Ioo (-s) s) :=
    (show LeftInvOn (height x e) (sectionAt H a) (Ioo (-s) s) from
      fun t ht => (h t ht).level).injOn
  exact infinite_of_injOn_mapsTo inj (fun t ht => (h t ht).root) (Ioo_infinite (by linarith))

theorem crowded {ρ s : ℝ} {a : Data 4} {z : Space}
    (h : ∀ t ∈ Ioo (-s) s, Trace H ρ a t)
    (src : (a,z) ∈ H.P.source) (close : dist x z < s) :
    z ∉ isolatedLocus a.1 a.2 := by
  intro iso
  let t := height x e z
  have ht : t ∈ Ioo (-s) s := abs_lt.mp ((norm_height x z C.axis.1).trans_lt close)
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
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcInterval
