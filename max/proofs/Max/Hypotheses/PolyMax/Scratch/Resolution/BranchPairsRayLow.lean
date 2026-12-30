import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySigned
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRobust
import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # Simultaneous failure of signed and unsigned escape tests

Any fixed factor can be demanded before both physical contraction
scales are chosen. The inequalities hold on a whole neighborhood
of the collision, including zeros of the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayLow

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsRayJet BranchPairsRaySigned
open BranchPairsScale (size)
open Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space}

structure Low (B : ℝ) (z : Joint (N m)) : Prop where
  off : ∀ i, z.2 ≠ z.1.1 i
  unsigned : B * ‖full m z‖ <
    PolyMax.Resolution.SplitScale.gap z.1.1 z.2 * Conditioned.slope z.1.1 z.1.2 z.2
  signed : Signed B z

theorem unsigned (mp : 0 < m) (good : Good u) (B : ℝ) :
    ∀ᶠ z in 𝓝 (base u,0), Low B z := by
  let b : Joint (N m) := (base u,0)
  have root := BranchPairsFrame.root mp good
  have cs : ContinuousAt (fun z : Joint (N m) => Conditioned.slope z.1.1 z.1.2 z.2) b := by
    have far (i) : dist b.2 (b.1.1 i) ≠ 0 := dist_ne_zero.mpr (root.1 _)
    unfold Conditioned.slope
    fun_prop (disch := exact pow_ne_zero _ (far _))
  have sp : 0 < Conditioned.slope b.1.1 b.1.2 b.2 :=
    Conditioned.slope_pos ⟨0,live _⟩ root.1
  have ok : ∀ᶠ z in 𝓝 b, ∀ i, B * ‖full m z‖ <
      dist z.2 (z.1.1 i) * Conditioned.slope z.1.1 z.1.2 z.2 := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) := by fun_prop
    refine (continuousAt_const.mul (ct mp good).norm).eventually_lt
      (c.continuousAt.mul cs) ?_
    have e : full m b = 0 := root.2
    change B * ‖full m b‖ < dist b.2 (b.1.1 i) * _
    rw [e,norm_zero,mul_zero]
    exact mul_pos (dist_pos.mpr (root.1 i)) sp
  have avoid : ∀ᶠ z in 𝓝 b, ∀ i, z.2 ≠ z.1.1 i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun z : Joint (N m) => z.1.1 i) := by fun_prop
    exact (continuousAt_snd.ne_iff_eventually_ne c.continuousAt).mp (root.1 i)
  filter_upwards [avoid,ok,BranchPairsRaySigned.uniform mp good B] with z off small sig
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j => dist z.2 (z.1.1 j)
  exact ⟨off,by rw [PolyMax.Resolution.SplitScale.gap,eq]; exact small i,sig⟩

theorem transfer {P : Joint (N m) → Prop} (near : ∀ᶠ z in 𝓝 (base u,0), P z) (c : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ a ∈ ball (data u w) (c*size m w.1 w.2),
      ∀ y : Space, ‖y‖ ≤ (2*(m:ℝ)+2)*w.2 → P (a,y) := by
  obtain ⟨r,pos,tiny⟩ := Metric.eventually_nhds_iff.mp near
  have short : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (2*(m:ℝ)+2)*w.2 < r :=
    (continuousAt_const.mul continuousAt_snd).eventually (gt_mem_nhds (by simpa using pos))
  filter_upwards [BranchPairsRobust.nested u pos c,short] with w covers small a ha y hy
  apply tiny
  rw [Prod.dist_eq,dist_zero_right]
  exact max_lt (covers ha) (hy.trans_lt small)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayLow
