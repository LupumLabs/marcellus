import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRegular
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRatios

/-! # Local retraction to balanced arrays and realizable ratios

The moving reference array is obtained by editing a single label.
Moving the observer to every nearby prescribed height on any balanced
input then uses only the ratios of the three untouched distances.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCorrection

open Electrostatics BranchArcFrame BranchCircleInverse BranchCircleBalanced
open BranchArcEdit BranchArcSystem Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev State := Data 4 × Space

variable {L M : ℕ} {p : Fin 4 → Space} {q : Fin 4 → ℝ}
  {x e v : Space} {a b : ℝ} (C : BranchChartLine.Param p q x e L M)

include C in
theorem adjust (h : Frame p x e v a b) (ok : Balanced (p,q) x) :
    ∃ g : Data 4 → State, g (p,q) = ((p,q),x) ∧ ContinuousAt g (p,q) ∧
      ∀ᶠ f in 𝓝 (p,q), Balanced (g f).1 (g f).2 ∧ ∃ u, f = (g f).1 + edit p x e v a b u := by
  let D := edit p x e v a b
  obtain ⟨f,init,c,hit⟩ := BranchCircleSolve.selector (smooth C.root.1 q D e)
    (BranchArcRegular.kernel C h ok.sum ok.active) (start ok D e)
  let g := fun z : Data 4 => (z+D (f (z,0)).1,x+(f (z,0)).2)
  have cg : ContinuousAt g (p,q) := by
    have cf : ContinuousAt (fun z => f (z,0)) (p,q) :=
      c.comp (f := fun z => (z,0)) (continuousAt_id.prodMk_nhds continuousAt_const)
    exact (continuousAt_id.add (D.continuous.continuousAt.comp cf.fst)).prodMk_nhds
      (continuousAt_const.add cf.snd)
  have ref : g (p,q) = ((p,q),x) := by simp [g,init]
  have off : ∀ᶠ z in 𝓝 (p,q), ∀ i, (g z).2 ≠ (g z).1.1 i := by
    refine eventually_all.mpr fun i => ?_
    have cp := (continuous_apply i).continuousAt.comp (f := fun z => (g z).1.1) cg.fst.fst
    exact (cg.snd.ne_iff_eventually_ne cp).mp (by
      simp only [Function.comp_apply,ref]; exact C.root.1 i)
  have live : ∀ᶠ z in 𝓝 (p,q), (g z).1.2 0 ≠ 0 := by
    have cq := (continuous_apply (0:Fin 4)).continuousAt.comp (f := fun z => (g z).1.2) cg.fst.snd
    exact cq.eventually_ne (by simp only [Function.comp_apply,ref]; exact ok.active)
  have sol : ∀ᶠ z in 𝓝 (p,q), system D x e z (f (z,0)) = 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hit
  refine ⟨g,ref,cg,?_⟩
  filter_upwards [sol,off,live] with z hz far nz
  refine ⟨recover far nz hz,-(f (z,0)).1,?_⟩
  simp [g,D]

include C in
theorem curve (ok : Balanced (p,q) x) :
    ∃ G : State × ℝ → Space, G (((p,q),x),0) = x ∧ ContinuousAt G (((p,q),x),0) ∧
      ∀ᶠ w : State × ℝ in 𝓝 (((p,q),x),0), Balanced w.1.1 w.1.2 →
        Equilibrium w.1.1.1 w.1.1.2 (G w) ∧ BranchChart.height x e (G w) = w.2 := by
  obtain ⟨f,init,c,hit⟩ := BranchCircleSolve.selector (BranchArcRatios.smooth p x e)
    (BranchArcRatios.kernel C ok) (BranchArcRatios.start p x e)
  let T := fun w : State × ℝ => ((w.1.1.1,w.1.2),w.2 • Z)
  have ct : Continuous T := by unfold T; fun_prop
  have eq : T (((p,q),x),0) = ((p,x),0) := by simp [T]
  have cg : ContinuousAt (f ∘ T) (((p,q),x),0) :=
    ContinuousAt.comp (g := f) (f := T) (by rw [eq]; exact c) ct.continuousAt
  have base : (f ∘ T) (((p,q),x),0) = x := by rw [Function.comp_apply,eq,init]
  have away : ∀ᶠ w : State × ℝ in 𝓝 (((p,q),x),0), (f ∘ T) w ≠ w.1.1.1 1 := by
    have p1 : Continuous (fun w : State × ℝ => w.1.1.1 1) := by fun_prop
    exact (cg.ne_iff_eventually_ne p1.continuousAt).mp (by rw [base]; exact C.root.1 _)
  have lim : Tendsto T (𝓝 (((p,q),x),0)) (𝓝 ((p,x),0)) := by
    simpa only [eq] using ct.tendsto (((p,q),x),0)
  refine ⟨_,base,cg,?_⟩
  filter_upwards [away,lim.eventually hit] with w far hw hn using BranchArcRatios.point hn far hw

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCorrection
