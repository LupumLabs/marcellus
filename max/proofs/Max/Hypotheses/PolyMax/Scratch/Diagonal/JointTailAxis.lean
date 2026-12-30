import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailFold
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRoster
import Max.Hypotheses.PolyMax.Resolution.BranchDichotomy

/-! # A component carrying three labels must fail at every observation

The test point may be a noncritical interior point, a limit of a
regular trajectory or a point off all the trajectories. The component
contains the original labels, whose regularity is used only to ensure
that they are equilibria.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailAxis

open Electrostatics Resolution Resolution.SplitScale Resolution.Component
open Resolution.BranchCone Resolution.BranchFold Resolution.BranchMoment
open Resolution.BranchPhysical BranchEigen BranchSpectrum
open Level JointTailComponent JointTailRoster Set
open Conditioned (slope slope_pos scale_eq)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m r L W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y e : Space} {z : Fin m → Space}

def Visible (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L W : ℕ) :=
  Gain p q x (L+2*W+34) ∨ ∃ e, Axis p q x e ∧ Test p q x e L W

theorem few (act : ∃ i, q i ≠ 0) (hx : x ∈ smallField p q (tau r))
    (fine : 2*L+4*W+94 ≤ 2^r) (vis : Visible p q x L W) :
    (cluster p q x r).encard ≤ 2 := by
  by_cases g : Gain p q x (L+2*W+34)
  · exact (JointTailRing.unique act hx (by omega) g).trans (by norm_num)
  obtain ⟨e,ax,test⟩ := vis.resolve_left g
  apply JointTailFold.two act hx _ test (by omega)
  by_contra no
  exact g (BranchEigen.gain act hx.1 ax test.1 (by omega) no)

theorem sub (act : ∃ i, q i ≠ 0) (s : Sample p q 0 z)
    (fine : 2*L+4*W+94 ≤ 2^r) (hx : x ∈ cell p q r y) (vis : Visible p q x L W) :
    (roster z (cell p q r y)).card ≤ 2 := by
  have eq : cell p q r y = cell p q r x := connectedComponentIn_eq hx
  rw [eq]
  have card := (counts s (cell p q r x)).trans (few act (connectedComponentIn_subset _ _ hx)
    fine vis)
  exact_mod_cast card

theorem every (act : ∃ i, q i ≠ 0) (s : Sample p q 0 z)
    (fine : 2*L+4*W+94 ≤ 2^r) (many : 2 < (roster z (cell p q r y)).card)
    (hx : x ∈ cell p q r y) :
    ¬Gain p q x (L+2*W+34) ∧
      ∀ e, Axis p q x e → Transverse p q x e L →
        Weak p q x e (L+2*W+31) ∧
        (2:ℝ)^W * (gap p x * |moment p q x e e|) < slope p q x := by
  have no := fun v => many.not_ge (sub act s fine hx v)
  have ng : ¬Gain p q x (L+2*W+34) := fun g => no (.inl g)
  refine ⟨ng,?_⟩
  intro e ax tr
  have off := (connectedComponentIn_subset _ _ hx).1
  exact ⟨Classical.byContradiction fun bad => ng (BranchEigen.gain act off ax tr (by omega) bad),
    lt_of_not_ge fun big => no (.inr ⟨e,ax,tr,big⟩)⟩

theorem whole (act : ∃ i, q i ≠ 0) (s : Sample p q 0 z)
    (fine : 2*L+4*W+94 ≤ 2^r) (many : 2 < (roster z (cell p q r y)).card) :
    ∀ x ∈ cell p q r y, BranchDichotomy.Exceptional p q x L W := by
  intro x hx
  rcases alternative (connectedComponentIn_subset _ _ hx).1 q L with flat | ⟨e,ax,tr⟩
  · exact .inl flat
  obtain ⟨w,small⟩ := (every act s fine many hx).2 e ax tr
  exact .inr ⟨e,ax,w,tr,small⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailAxis
