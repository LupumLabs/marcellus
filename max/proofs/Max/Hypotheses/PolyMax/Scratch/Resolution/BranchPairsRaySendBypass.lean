import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendZone
import Max.Hypotheses.PolyMax.Diagonal.JointPolynomialCrowd

/-! # No plane excursion or admissible sphere crossing

Every reached position is tested against every arriving label.
The point on a sphere used below can be any regular visit. Its
distance to every label is between one half and two. This rules
out a wide exterior with an actual live interior charge.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBypass

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open Diagonal RaySurface RayAngle BranchPairsRayWeakWide
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open BranchPairsRayWeakStrip BranchPairsRayWeakRoom BranchPairsRayFocusRealize
open BranchPairsRayFocusScale BranchPairsRayBasin BranchPairsRaySendCommon
open BranchPairsRaySendZone JointTailChord RayIntegral RayTrace
open PolyMax.Resolution.SplitScale

set_option autoImplicit false
noncomputable section


variable {m e d L K : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {B R h δ s γ r : ℝ} {x y : Space}

theorem pane (test : Replay (Fit e s d L K γ) a B R h δ)
    (b : Basin a z B R h δ) (stay : Stays a z h γ)
    (arr : y ∈ RayReached.ends b.sample) (view : bearing a.1 a.2 y ∈ window γ)
    (U : Set Space) : y ∉ JointTailVisit.seen b.sample U L K := by
  rintro ⟨j,_,c,_,_,_,_,⟨⟨t,x⟩,hx,near⟩,⟨v,w⟩,hw,far⟩
  let r := reach a.1 c (bits L K)
  change dist c x < r / 64 at near
  change 4 * r < dist c w at far
  have rp : 0 < r := by linarith only [near,dist_nonneg (x := c) (y := x)]
  have low := stay j _ arr.1.2 view t x (subset_closure hx)
  have high := stay j _ arr.1.2 view v w (subset_closure hw)
  have bound := confined (thin test) (BranchPairsRayFocusScale.positive _) (bounded _)
    low high (show dist c x ≤ r/8 by linarith only [near,rp]) (fit le_rfl a.1 c)
  linarith only [bound,rp,far]

theorem wide (test : Replay (Fit e s d L K γ) a B R h δ)
    (inside : x ∈ zone m h) (i : Fin (N m)) (near : dist x (a.1 i) < r)
    (S : Finset (Fin (N m))) (M : ℕ) :
    ¬ RayPruneSectionWide.Wide a.1 a.2 (a.1 i) S M r := by
  intro w
  have loc := test.2 x inside
  have big : (8:ℝ) ≤ RayPruneSectionWide.depth M :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have all : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    by_contra notmem
    have far := w.ext j (Finset.mem_compl.mpr notmem)
    have low : 1/2 < r := (loc.safe.2.2 i).trans near
    have close : dist (a.1 i) (a.1 j) ≤ 2 + 2 :=
      (dist_triangle _ x _).trans (add_le_add
        (by rw [dist_comm]; exact loc.safe.1.2.near i) (loc.safe.1.2.near j))
    linarith only [close,far,low,mul_le_mul_of_nonneg_right big w.rp.le]
  have le := w.light
  rw [all,RaySplit.grade,Finset.compl_univ,Finset.sum_empty] at le
  have load : 0 < RaySplit.load a.2 Finset.univ :=
    Finset.sum_pos (fun k _ => abs_pos.mpr (test.1.1.regular.1.active k))
      Finset.univ_nonempty
  exact (mul_pos (RayPruneSectionWide.pos _) (div_pos load (pow_pos w.rp 3))).not_ge le

theorem sphere (test : Replay (Fit e s d L K γ) a B R h δ)
    (b : Basin a z B R h δ) (stay : Stays a z h γ)
    (arr : y ∈ RayReached.ends b.sample) (view : bearing a.1 a.2 y ∈ window γ)
    (i : Fin (N m)) (r : ℝ) : y ∉ RayPruneSectionHits.seen b.sample (a.1 i) r L K := by
  rintro ⟨⟨_,_,S,_,_,w,_⟩,j,_,⟨⟨t,x⟩,hit,near⟩,_⟩
  exact wide test (stay j _ arr.1.2 view t x (subset_closure hit)) i near S _ w

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBypass
