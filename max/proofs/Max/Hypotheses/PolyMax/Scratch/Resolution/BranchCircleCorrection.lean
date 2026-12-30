import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleBalanced

/-! # Continuous choices of balanced data and a ratio chart

The correction moves only the first label and is zero at the
reference. The ratio chart then applies uniformly to every nearby
balanced input, whether or not obtained from that correction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCorrection

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse BranchCircleBalanced
open BranchCircleEdit BranchCircleSystem BranchCircleRatios Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev State := Data 4 × Space

def initial : State := (reference,0)
def corrected (a : Data 4) (w : Unknown) : State := (a+edit w.1,observer w)

theorem adjust :
    ∃ g : Data 4 → State, g reference = initial ∧ ContinuousAt g reference ∧
      ∀ᶠ a in 𝓝 reference, Balanced (g a).1 (g a).2 ∧ ∃ v, a = (g a).1 + edit v := by
  obtain ⟨f,init,c,hit⟩ := BranchCircleSolve.selector BranchCircleSystem.smooth
    BranchCircleRegular.kernel BranchCircleSystem.start
  let g := fun a => corrected a (f (a,0))
  have cg : ContinuousAt g reference := by
    have cf : ContinuousAt (fun a => f (a,0)) reference :=
      c.comp (f := fun a => (a,0)) (continuousAt_id.prodMk_nhds continuousAt_const)
    exact (continuousAt_id.add (edit.continuous.continuousAt.comp cf.fst)).prodMk_nhds
      (observer.continuous.continuousAt.comp cf)
  have ref : g reference = initial := by simp [g,corrected,init,initial]
  have off : ∀ᶠ a in 𝓝 reference, ∀ i, (g a).2 ≠ (g a).1.1 i := by
    refine eventually_all.mpr fun i => ?_
    have cp := (continuous_apply i).continuousAt.comp (f := fun a => (g a).1.1) cg.fst.fst
    exact (cg.snd.ne_iff_eventually_ne cp).mp (by
      simp only [Function.comp_apply,ref]; exact (root 0).1 i)
  have live : ∀ᶠ a in 𝓝 reference, (g a).1.2 0 ≠ 0 := by
    have cq := (continuous_apply (0:Fin 4)).continuousAt.comp (f := fun a => (g a).1.2) cg.fst.snd
    exact cq.eventually_ne (by
      simp only [Function.comp_apply,ref]; simp [initial,reference,q])
  have sol : ∀ᶠ a in 𝓝 reference, system a (f (a,0)) = 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hit
  refine ⟨g,ref,cg,?_⟩
  filter_upwards [sol,off,live] with a ha far nz
  refine ⟨⟨⟨far,congrArg Prod.fst ha⟩,congrArg Prod.fst (congrArg Prod.snd ha),
    congrArg Prod.snd (congrArg Prod.snd ha),nz⟩,-(f (a,0)).1,?_⟩
  simp [g,corrected]

theorem curve :
    ∃ G : State × ℝ → Space, G (initial,0) = 0 ∧ ContinuousAt G (initial,0) ∧
      ∀ᶠ w : State × ℝ in 𝓝 (initial,0), BranchCircleBalanced.Balanced w.1.1 w.1.2 →
        Equilibrium w.1.1.1 w.1.1.2 (G w) ∧ ⟪e,G w⟫ = w.2 := by
  obtain ⟨f,init,c,hit⟩ := BranchCircleSolve.selector BranchCircleRatios.smooth
    BranchCircleRatios.kernel BranchCircleRatios.start
  let T := fun w : State × ℝ => ((w.1.1.1,w.1.2),w.2 • e)
  have ct : Continuous T := by unfold T; fun_prop
  have eq : T (initial,0) = ((p,0),0) := by simp [initial,reference,T]
  have cg : ContinuousAt (f ∘ T) (initial,0) := by
    exact ContinuousAt.comp (g := f) (f := T) (by rw [eq]; exact c) ct.continuousAt
  have base : (f ∘ T) (initial,0) = 0 := by rw [Function.comp_apply,eq,init]
  have away : ∀ᶠ w in 𝓝 (initial,(0:ℝ)), (f ∘ T) w ≠ w.1.1.1 1 := by
    have p1 : Continuous (fun w : State × ℝ => w.1.1.1 1) := by fun_prop
    exact (cg.ne_iff_eventually_ne p1.continuousAt).mp (by rw [base]; exact (root 0).1 _)
  have lim : Tendsto T (𝓝 (initial,0)) (𝓝 ((p,0),0)) := eq ▸ ct.continuousAt
  refine ⟨_,base,cg,?_⟩
  filter_upwards [away,lim.eventually hit] with w far hw h using point h far hw

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCorrection
