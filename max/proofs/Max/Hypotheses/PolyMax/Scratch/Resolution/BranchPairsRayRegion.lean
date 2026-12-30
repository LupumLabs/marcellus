import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayCone
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFaces

/-! # A fixed ball cut by two planes moving with the collision

If every field in the positive cone inside the closed region lies
in its interior, then every connected set of such points meeting
the region is trapped. The same holds for all its limit points
provided the closed region contains no poles.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRegion

open BranchArcSystem BranchCircleInverse BranchPairsData BranchPairsRayJet BranchPairsRayCone
open BranchPairsRayFaces Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {h r δ : ℝ} {a : Data (N m)} {y : Space} {S : Set Space}

def region (m : ℕ) (h r : ℝ) :=
  closedBall (0:Space) r ∩ axial ⁻¹' Icc (left m h) (right m h)

theorem ct : Continuous axial := by unfold axial; fun_prop

theorem closed (m : ℕ) (h r : ℝ) : IsClosed (region m h r) :=
  isClosed_closedBall.inter (isClosed_Icc.preimage ct)

theorem inside (short : ‖y‖ < r) (lo : left m h < axial y) (hi : axial y < right m h) :
    y ∈ interior (region m h r) := by
  have op : IsOpen (ball (0:Space) r ∩ axial ⁻¹' Ioo (left m h) (right m h)) :=
    (isOpen_ball (x := (0:Space)) (ε := r)).inter (isOpen_Ioo.preimage ct)
  refine interior_maximal (inter_subset_inter ball_subset_closedBall
    (preimage_mono Ioo_subset_Icc_self)) op ⟨?_,lo,hi⟩
  rwa [mem_ball,dist_zero_right]

structure Wall (a : Data (N m)) (h r δ : ℝ) : Prop where
  off : ∀ y ∈ region m h r, ∀ i, y ≠ a.1 i
  shield : ∀ y ∈ region m h r, Up (evaluate a y) →
    y ∈ interior (region m h r) ∧ ‖evaluate a y‖ ≤ δ ∧ ‖side y‖ ≤ δ ∧
      ‖y‖ ≤ (2*(m:ℝ)+2)*h

theorem confine (wall : Wall a h r δ) (conn : IsPreconnected S)
    (st : (S ∩ region m h r).Nonempty) (cone : ∀ y ∈ S, Up (evaluate a y)) :
    ∀ y ∈ closure S, y ∈ region m h r ∧ Up (evaluate a y) := by
  obtain ⟨z,zs,zr⟩ := st
  have sub : S ⊆ interior (region m h r) := by
    refine conn.subset_of_closure_inter_subset isOpen_interior
      ⟨z,zs,(wall.shield _ zr (cone z zs)).1⟩ ?_
    intro y hy
    exact (wall.shield _ (closure_minimal interior_subset (closed m h r) hy.1) (cone _ hy.2)).1
  intro y hy
  have reg := closure_minimal (sub.trans interior_subset) (closed m h r) hy
  have f : ContinuousAt (evaluate a) y :=
    (analyticAt_field (wall.off y reg) a.2).continuousAt
  refine ⟨reg,?_⟩
  by_contra! bad
  have neg : 4*axial (evaluate a y) < ‖evaluate a y‖ := lt_of_not_ge bad
  have c := (continuousAt_const.mul (ct.continuousAt.comp f)).eventually_lt f.norm neg
  obtain ⟨w,ws,small⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually c).exists
  exact (cone w ws).not_gt small

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRegion
