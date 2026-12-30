import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelCommon
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrice

/-! # Every listed fold can cost arbitrarily many bits

A single connected set witnesses every test. Its additional point
lies outside each allowed sphere, forcing a small simultaneous
physical defect somewhere on that sphere. This also works for a
column with only one event. The minimum derivative cost is still
finite at each individual event.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelCost

open Electrostatics Challenge Set CancelCommon EventRestriction EventTube EventZeros FoldPrice

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableTip Resolution.Component

variable {n B K : ℕ} [NeZero n] {A : P n} {R E : Type*}
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop} {τ : ℝ}

theorem roots (h : Shared τ B A x y) (r s : R) :
    x s ∈ connectedComponentIn (smallField A.1 A.2 τ) (x r) := by
  obtain ⟨_,_,con,⟨mem,_⟩,sub⟩ := h
  exact con.subset_connectedComponentIn (mem r) (fun _ a => (sub a).1) (mem s)

theorem cell (h : Joint τ B A x i y L) (j : Fin n) (a b : E) :
    (y b).2.1 ∈ EventTube.cell A.1 A.2 j B (y a).2.1 := by
  obtain ⟨_,_,con,⟨_,mem,_⟩,sub⟩ := h.shared
  exact con.subset_connectedComponentIn (mem a)
    (fun _ c => CancelScore.small (sub c).2 j (h.data.active j)) (mem b)

theorem vanishes (h : Joint τ B A x i y L) (e : E) :
    Vanishing A.1 A.2 (i e) (y e).2.1 := by
  have crit := (h.table.events e).2.2.1
  rw [Prepared.path] at crit
  refine ((event (t := (y e).1)).mp ⟨crit.root,fun reg => ?_⟩).1
  have inj := reg.2.1
  rw [fderiv_field crit.root.1] at inj
  exact crit.ne (inj (crit.ker.trans (map_zero _).symm))

theorem narrow (h : Joint τ B A x i y L) (e : E) :
    Narrow A.1 A.2 (i e) B (y e).2.1 := by
  obtain ⟨U,_,con,⟨_,mem,w,hw,distw⟩,sub⟩ := h.shared
  refine ⟨EventCompact.radius h.data (vanishes h e),?_⟩
  intro r ball
  have inside : r ∈ Icc (dist (y e).2.1 (y e).2.1) (dist (y e).2.1 w) :=
    ⟨by rw [dist_self]; exact ball.pos.le,(ball.small 0).trans (distw e).le⟩
  obtain ⟨u,hu,eq⟩ := con.intermediate_value (mem e) hw
    (continuous_const.dist continuous_id).continuousOn inside
  exact ⟨u,eq,(CancelScore.small (sub hu).2 (i e) (h.data.active _)).2⟩

omit [NeZero n] in
theorem large :
    ∃ D : ℕ, ∀ {n : ℕ} [NeZero n] {A : P n} {R E : Type*}
      {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop} {τ : ℝ} {B K : ℕ},
      Joint τ B A x i y L → 2*K+D ≤ B →
      ∀ e, K < cost A.1 A.2 (i e) (y e).2.1 ∧ Weak A.1 A.2 (i e) (y e).2.1 K := by
  obtain ⟨D,test⟩ := FoldPrice.narrow
  refine ⟨D,?_⟩
  intro n _ A R E x i y L τ B K h le e
  have a := h.data.active (i e)
  have z := vanishes h e
  have r : FoldInjective.Regular A.1 A.2 (i e) (y e).2.1 :=
    fun v c => (h.data.simple _ _).fold _ v c
  have bound := test a z r (narrow h e)
  have big : K < cost A.1 A.2 (i e) (y e).2.1 := by omega
  exact ⟨big,(weak_iff a z r).mp big⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelCost
