import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSide

/-! # Choosing the unique nearest label before the generic perturbation

Choose the splitting t first. The observation scale h may then be
arbitrarily small. The direction test only uses the fixed limiting
inverse and the sign of one projection. In particular it is independent
of the final perturbation, the selected start and the terminal height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSelect

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsGeneric
open BranchPairsData BranchPairsDirections BranchPairsRayJet BranchPairsChart
open BranchPairsRayBasin BranchPairsRayFocus BranchPairsRayFocusGap
open BranchPairsScale (size)
open Filter Topology Metric Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} (C : Model u L)
  {η K c r t h : ℝ} {k : Fin 2}

def One (k : Fin 2) (a : Data (N m)) (h δ : ℝ) :=
  ∀ y ∈ tube a h δ, 0 ≤ ⟪tip u k,C.B (evaluate a y)⟫ → Closest a (mark m k) y

theorem origin (good : Good u) (tp : 0 < t) (h : ℝ) (rp : 0 < r) (hr : r < 1)
    (i : Fin (N m)) :
    ∀ᶠ a in 𝓝 (shrink (data u (t,h)) i r), ‖C.B (evaluate a 0)‖ < r/16 := by
  let b := data u (t,h)
  let a := shrink b i r
  have old (j : Fin (N m)) : (0:Space) ≠ b.1 j := by
    simpa [b,data] using BranchPairsAxis.off good tp.le 0 j
  have ct : ContinuousAt (fun z : Data (N m) => evaluate z 0) a :=
    (BranchCircleInverse.smooth contDiffAt_id contDiffAt_const
      (BranchPairsRayFocus.off b i hr old)).continuousAt
  have atZero : evaluate a 0 = 0 := by
    change field (shrink b i r).1 (shrink b i r).2 0 = _
    rw [fixed b i hr]
    have eq := BranchPairsAxis.actual good tp.le h 0
    simpa [b,data,BranchPairsScale.axial] using eq
  exact (C.B.continuous.continuousAt.comp ct).norm.eventually
    (gt_mem_nhds (by change ‖C.B (evaluate a 0)‖ < _; rw [atZero,map_zero,norm_zero]; positivity))

theorem inside (u : Idx m → Space) (cp : 0 < c) :
    ∃ η > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      let r := η*size m w.1 w.2
      r < 1 ∧ ∀ i, shrink (data u w) i r ∈ ball (data u w) (c*size m w.1 w.2) := by
  let H := ‖base u‖ + 1
  have pp : 0 < H := by unfold H; positivity
  let α := c/(4*H)
  have ap : 0 < α := by unfold α; positivity
  have near : ∀ᶠ w in 𝓝 (0:ℝ × ℝ), ‖data u w‖ < H :=
    (BranchPairsData.close u).norm.eventually (gt_mem_nhds (by unfold H base; linarith))
  have small : ∀ᶠ w in 𝓝 (0:ℝ × ℝ), α * size m w.1 w.2 < 1 := by
    have ct : Continuous (fun w : ℝ × ℝ => α * size m w.1 w.2) := by unfold size; fun_prop
    exact ct.continuousAt.eventually (gt_mem_nhds (by simp [size]))
  refine ⟨α,ap,?_⟩
  filter_upwards [near,small] with w le lt tp hp
  have sp := BranchPairsMargin.positive m tp hp
  refine ⟨lt,fun i => mem_ball.mpr ?_⟩
  refine (BranchPairsRayFocus.close _ _ (mul_pos ap sp).le lt).trans_lt ?_
  unfold α
  field_simp
  linarith

theorem choose (mp : 0 < m) (good : Good u) (cp : 0 < c) (K : ℝ) (k : Fin 2) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → Room m w.1 w.2 →
      ∃ a ∈ ball (data u w) (c*size m w.1 w.2), Generic a ∧
        One C k a w.2 (K*size m w.1 w.2) := by
  obtain ⟨α,ap,shift⟩ := inside u cp
  obtain ⟨b,bp,sign⟩ := Metric.eventually_nhds_iff.mp (signs u)
  have hn : 4 ≤ N m := by unfold N; omega
  filter_upwards [BranchPairsRayFocusSide.face C good ap cp K,shift,
    BranchPairsRobust.nested u bp c,continuousAt_fst.eventually (width m)]
    with w face close sub wide tp hp room
  let r := α*size m w.1 w.2
  have rp : 0 < r := mul_pos ap (BranchPairsMargin.positive m tp hp)
  obtain ⟨hr,inBall⟩ := close tp hp
  let v := shrink (data u w) (mark m k) r
  have stays := BranchPairsRayFocusOpen.stable good tp.le rp hr wide room k
  have near : ∀ᶠ a in 𝓝 v, a ∈ ball (data u w) (c*size m w.1 w.2) :=
    isOpen_ball.mem_nhds (inBall (mark m k))
  obtain ⟨a,⟨prep,gp,all⟩,ha,origin,near⟩ := ((SignSpread.GenericDense.full hn v).and_eventually
    (near.and
      ((origin C good tp w.2 rp hr (mark m k)).and stays))).exists
  refine ⟨a,ha,⟨prep,gp,all,sign (sub ha)⟩,?_⟩
  exact fun y hy hi => near y hy.1 (face tp hp a ha origin y hy k hi)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSelect
