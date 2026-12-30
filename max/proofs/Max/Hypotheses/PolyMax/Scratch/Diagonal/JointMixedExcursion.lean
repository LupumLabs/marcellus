import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMeeting

/-! # Two hits of any intermediate original force level

A mixed component is minimal between its two starts. Cutting it at
a level below its peak excursion therefore gives at least two points.
Their spatial positions are distinct even if their times differ.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedExcursion

open Electrostatics Conditioned Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedContinuum JointMixedComponent
open JointMixedNetwork JointMixedLocus JointMixedMinority JointMixedRegions

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {C : Block} {x y : Space}

theorem twice {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X} {K : Set X}
    {f : X → ℝ} (m : MinimalJoin a b K) (cont : ContinuousOn f K)
    (low : f a < 0) (last : f b < 0) (high : ∃ w ∈ K, 0 < f w) :
    ∃ z ∈ K, ∃ u ∈ K, f z = 0 ∧ f u = 0 ∧ z ≠ u := by
  let A := K ∩ f ⁻¹' Ici 0
  let B := K ∩ f ⁻¹' Iic 0
  have ca : IsClosed A := cont.preimage_isClosed_of_isClosed m.compact.isClosed isClosed_Ici
  have cb : IsClosed B := cont.preimage_isClosed_of_isClosed m.compact.isClosed isClosed_Iic
  have cov : K ⊆ A ∪ B := fun w hw =>
    (le_total 0 (f w)).imp (fun h => ⟨hw,h⟩) (fun h => ⟨hw,h⟩)
  have rich : ¬ (K ∩ (A ∩ B)).Subsingleton := by
    obtain ⟨w,hw,lt⟩ := high
    exact fun small => lt.not_ge (m.keep ca cb cov small ⟨m.first,low.le⟩ ⟨m.last,last.le⟩ hw).2
  obtain ⟨z,hz,u,hu,ne⟩ := not_subsingleton_iff.mp rich
  have val (w) (hw : w ∈ K ∩ (A ∩ B)) : f w = 0 := le_antisymm hw.2.2.2 hw.2.1.2
  exact ⟨z,hz.1,u,hu.1,val _ hz,val _ hu,ne⟩

theorem least (r : Ready p q) (d : Directed q i j) (h : JointWeakDeletePolynomialContact.Link p q i j x y) :
    MinimalJoin ((0:ℝ),x) (0,y) (component p q i j x) := by
  obtain ⟨cp,con⟩ := complete r d h.1
  refine ⟨cp,con.2,seated h.1 i j,((link r d).mp h).2.2.2,?_⟩
  intro S sub cp pc sx sy
  have eq := (JointMixedComponent.pair r d (distinct h) (sub.trans
    (connectedComponentIn_subset ..)) cp ⟨⟨_,sx⟩,pc⟩ sx sy).1
  exact eq.ge

variable [NeZero n] {τ : ℝ}

def above (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (C : Block) :=
  ∃ w ∈ C, τ * scale p q w.2 < ‖field p q w.2‖

def observation (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (τ : ℝ)
    (e : Edge n) (z : Space) :=
  ‖field p q z‖ = τ * scale p q z ∧
    ∃ t ∈ Ioo (0:ℝ) 1, (t,z) ∈ e.2 ∧ Equilibrium p (load q (merge q e.1 j) t) z

theorem levels (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T)
    (tp : 0 < τ) (up : above p q τ C) :
    ∃ z w, observation p q j τ ⟨i,C⟩ z ∧ observation p q j τ ⟨i,C⟩ w ∧ z ≠ w := by
  obtain ⟨x,_,y,_,pair,rfl⟩ := (member r d).mp h
  let K := component p q i j x
  let f (w : ℝ × Space) := ‖field p q w.2‖ - τ * scale p q w.2
  have live : ∃ k, q k ≠ 0 := ⟨i,r.prepared.active i⟩
  have actual := (exhausted r d pair.1 (distinct pair) ((link r d).mp pair).2.2.2).2
  have cont : ContinuousOn f K := by
    intro w hw
    have off := (actual w hw).2.1
    have cs : ContinuousAt (slope p q) w.2 := by
      unfold Conditioned.slope
      fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr (off _)))
    have ct : ContinuousAt (scale p q) w.2 := by
      rw [show scale p q = fun z => Resolution.SplitScale.gap p z * slope p q z from
        funext (scale_eq p q)]
      exact (RayLayers.gap_cont p).continuousAt.mul cs
    exact (((analyticAt_field off q).continuousAt.norm.sub (continuousAt_const.mul ct)).comp
      (f := Prod.snd) continuousAt_snd).continuousWithinAt
  have low (z) (root : Equilibrium p q z) : f (0,z) < 0 := by
    apply sub_neg.mpr
    rw [root.2,norm_zero]
    exact mul_pos tp (Resolution.Component.scale_positive live root.1)
  have high : ∃ w ∈ K, 0 < f w := by
    obtain ⟨w,hw,lt⟩ := up
    exact ⟨w,hw,sub_pos.mpr lt⟩
  obtain ⟨z,hz,w,hw,v,u,ne⟩ := twice (least r d pair) cont
    (low x pair.1) (low y pair.2.1) high
  have seen (a) (ha : a ∈ K) (e : f a = 0) : observation p q j τ ⟨i,K⟩ a.2 := by
    obtain ⟨lt,root⟩ := actual a ha
    refine ⟨sub_eq_zero.mp e,a.1,⟨lt_of_le_of_ne (connectedComponentIn_subset _ _ ha).1.1 ?_,lt⟩,
      ha,root⟩
    rintro eq
    have h0 : ((0:ℝ),a.2) ∈ K := by rw [eq]; exact ha
    exact (low _ (zero h0)).ne e
  exact ⟨_,_,seen _ hz v,seen _ hw u,fun eq => ne (JointMixedMeeting.position r d
    (connectedComponentIn_subset _ _ hz) (connectedComponentIn_subset _ _ hw) eq)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedExcursion
