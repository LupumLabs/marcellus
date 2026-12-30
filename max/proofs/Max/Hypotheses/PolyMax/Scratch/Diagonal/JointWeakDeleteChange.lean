import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePairs

/-! # A singular observation between opposite roots

The observation is off every site and has strictly positive field
norm. It need not be an ordinary fold, and distinct pairs may use
the same observation. The endpoints of the pairs are all distinct.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteChange

open Electrostatics Conditioned Set
open JointWeakDeleteCell JointWeakDeleteIndex JointWeakDeleteCluster JointWeakDeletePairs
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {δ : ℝ} {T : Finset Space}

def Critical (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (x : Space) :=
  ∃ z ∈ cell p q δ x, (∀ i, z ≠ p i) ∧ jac p q z = 0 ∧
    0 < ‖field p q z‖ ∧ ‖field p q z‖ < 1024*δ * scale p q z

theorem change (r : Regular p q) (hx : x ∈ cell p q δ x)
    (hy : y ∈ cell p q δ x) (pos : 0 < jac p q x) (neg : jac p q y < 0) :
    Critical p q δ x := by
  have sub : cell p q δ x ⊆ smallField p q (1024*δ) := connectedComponentIn_subset _ _
  have cont : ContinuousOn (jac p q) (cell p q δ x) := by
    intro z hz
    have smooth : ContDiffAt ℝ 1 (field p q) z := (analyticAt_field (sub hz).1 q).contDiffAt
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (smooth.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  obtain ⟨z,hz,zero⟩ := isPreconnected_connectedComponentIn.intermediate_value hy hx cont
    (show (0:ℝ) ∈ Icc (jac p q y) (jac p q x) from ⟨neg.le,pos.le⟩)
  refine ⟨z,hz,(sub hz).1,zero,norm_pos_iff.mpr ?_,(sub hz).2⟩
  intro eq
  have good := (r z ⟨(sub hz).1,eq⟩).2
  exact (LinearEquiv.ofBijective (fderiv ℝ (field p q) z).toLinearMap good).isUnit_det'.ne_zero
    zero

theorem matched (r : Regular p q) (δ : ℝ) (T : Finset Space) :
    ∃ f g : Row p q δ T → Space, Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧ ∀ i,
      Equilibrium p q (f i) ∧ Equilibrium p q (g i) ∧
      0 < jac p q (f i) ∧ jac p q (g i) < 0 ∧
      g i ∈ cell p q δ (f i) ∧ Critical p q δ (f i) := by
  obtain ⟨f,g,hf,hg,ne,loc⟩ := pack p q δ T
  refine ⟨f,g,hf,hg,ne,fun i => ?_⟩
  obtain ⟨l,pos,u,neg⟩ := loc i
  obtain ⟨a,b⟩ := (mem r).mp l
  obtain ⟨c,d⟩ := (mem r).mp u
  have hit : g i ∈ cell p q δ (f i) := by rw [recover a]; exact c
  exact ⟨b,d,pos,neg,hit,change r (by rw [recover a]; exact a) hit pos neg⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteChange
