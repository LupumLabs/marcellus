import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakJet
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayUniform
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayBasin

/-! # An open physical neighborhood for any fixed aperture

The aperture controls the slab and allowed data perturbation. The
force and transverse displacement bounds hold on a common open ball
of arrays, at the scale of the collision. The broader observation
zone is the same one used in the original strip.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakCage

open BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsDirections
open BranchPairsData BranchPairsChart BranchPairsRayJet BranchPairsRayWeakJet
open BranchPairsRayRegion BranchPairsRayFaces BranchPairsRayWall BranchPairsRayBasin
open BranchPairsScale (size)
open Metric Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L}
  {P t h r δ M : ℝ} {a : Data (N m)}

def Cage (P : ℝ) (a : Data (N m)) (h r : ℝ) :=
  ∀ y ∈ region m h r, Wide P (evaluate a y) →
    y ∈ interior (region m h r) ∧ y ∈ zone m h

def Tight (P : ℝ) (a : Data (N m)) (h r D : ℝ) :=
  ∀ y ∈ region m h r, Wide P (evaluate a y) →
    y ∈ interior (region m h r) ∧ y ∈ tube a h D

theorem basic {D : ℝ} (tight : Tight P a h r D) : Cage P a h r := by
  intro y hy up
  have info := tight y hy up
  exact ⟨info.1,info.2.1⟩

theorem make_tube (C : Model u L) (mp : 0 < m) (good : Good u) (pl : 1 ≤ P)
    (hp : 0 < h) (tp : 0 < t) (dp : 0 < δ)
    (near : P * (cost C * dist a (data u (t,h))) ≤ δ*size m t h/8)
    (jet : ∀ y ∈ region m h r,
      P * ‖evaluate a y - evaluate (data u (t,h)) (axial y • Z) - J u (side y)‖ ≤
        ‖side y‖ / (64 * cost C) + P * (cost C * dist a (data u (t,h))))
    (low : ∀ z, z = left m h ∨ z = right m h →
      BranchPairsScale.axial m t h z < -(δ*size m t h))
    (high : ∀ z, |z| ≤ (2*(m:ℝ)+1) * h → |BranchPairsScale.axial m t h z| < size m t h * M)
    (thin : width C (P*M) δ * size m t h < h) (fit : (2*(m:ℝ)+2) * h < r) :
    Tight P a h r (width C (P*M) δ * size m t h) := by
  intro y hy up
  let f := BranchPairsScale.axial m t h (axial y)
  let s := size m t h
  have pos : 0 < s := BranchPairsMargin.positive m tp hp
  have weight : 0 < δ*s := mul_pos dp pos
  have err : P * ‖evaluate a y - f • Z - J u (side y)‖ ≤ ‖side y‖ / (64 * cost C) + δ*s/8 := by
    have eq : evaluate (data u (t,h)) (axial y • Z) = f • Z :=
      BranchPairsAxis.actual good tp.le h _
    rw [← eq]
    exact (jet y hy).trans (add_le_add le_rfl near)
  obtain ⟨forced,tight⟩ := gain C mp good pl weight.le up err
  have miss (e : axial y = left m h ∨ axial y = right m h) : False := by
    have neg : f < -(δ*s) := low _ e
    have sink := mul_le_mul_of_nonpos_right pl (neg.trans (neg_lt_zero.mpr weight)).le
    linarith only [forced,neg,weight,norm_nonneg (evaluate a y),sink]
  have range : |axial y| ≤ (2*(m:ℝ)+1) * h := length hp _ hy.2
  have small : f ≤ s * M := (le_abs_self _).trans (high _ range).le
  have paid : ‖evaluate a y‖ ≤ (5*(P*M)+δ)*s := by
    linarith only [forced,mul_le_mul_of_nonneg_left small (zero_le_one.trans pl)]
  have cheap : ‖side y‖ ≤ width C (P*M) δ*s := by
    refine tight.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right ..) pos.le))
    rw [mul_assoc (cost C)]
    exact mul_le_mul_of_nonneg_left (by linarith only [paid]) (positive C).le
  have room : ‖y‖ ≤ (2*(m:ℝ)+2) * h := by
    have d := norm_le_norm_sub_add y (axial y • Z)
    rw [norm_smul,Real.norm_eq_abs,BranchSixData.norm_Z,mul_one] at d
    change ‖y‖ ≤ ‖side y‖ + |axial y| at d
    linarith only [d,range,cheap.trans_lt thin]
  exact ⟨inside (room.trans_lt fit)
      (hy.2.1.lt_of_ne fun eq => miss (Or.inl eq.symm))
      (hy.2.2.lt_of_ne fun eq => miss (Or.inr eq)),
    by simpa only [zone,mem_closedBall,dist_zero_right] using room,
    paid.trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le),cheap⟩

theorem make (C : Model u L) (mp : 0 < m) (good : Good u) (pl : 1 ≤ P)
    (hp : 0 < h) (tp : 0 < t) (dp : 0 < δ)
    (near : P * (cost C * dist a (data u (t,h))) ≤ δ*size m t h/8)
    (jet : ∀ y ∈ region m h r,
      P * ‖evaluate a y - evaluate (data u (t,h)) (axial y • Z) - J u (side y)‖ ≤
        ‖side y‖ / (64 * cost C) + P * (cost C * dist a (data u (t,h))))
    (low : ∀ z, z = left m h ∨ z = right m h →
      BranchPairsScale.axial m t h z < -(δ*size m t h))
    (high : ∀ z, |z| ≤ (2*(m:ℝ)+1) * h → |BranchPairsScale.axial m t h z| < size m t h * M)
    (thin : width C (P*M) δ * size m t h < h) (fit : (2*(m:ℝ)+2) * h < r) :
    Cage P a h r := by
  exact basic (make_tube C mp good pl hp tp dp near jet low high thin fit)

theorem common_tube (mp : 0 < m) (good : Good u) (pl : 1 ≤ P) :
    ∃ r > 0, ∃ c > 0, ∃ K > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∀ a ∈ ball (data u w) (c*size m w.1 w.2), Tight P a w.2 r (K*size m w.1 w.2) := by
  have pp := zero_lt_one.trans_le pl
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨s,sp,jet⟩ := tighter C pp
  obtain ⟨δ,ep,low⟩ := both mp
  obtain ⟨M,mp',high⟩ := BranchPairsBlowup.uniform m (2*(m:ℝ)+1)
  let K := width C (P*M) δ
  let r := s/2
  have cp := positive C
  let c := δ/(8*P*cost C)
  have small : 0 < c := by unfold c; positivity
  have rp : 0 < r := half_pos sp
  have rs : r < s := half_lt_self sp
  have room : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (2*(m:ℝ)+2)*w.2 < r :=
    (continuousAt_const.mul continuousAt_snd).eventually
      (gt_mem_nhds (show (2*(m:ℝ)+2)*(0:ℝ × ℝ).2 < r by simpa using rp))
  have kp : 0 < K := lt_max_of_lt_left (by positivity)
  refine ⟨r,rp,c,small,K,kp,?_⟩
  filter_upwards [low,high,room,BranchPairsDrop.slack mp K,
    BranchPairsRobust.nested u rp c] with w faces upper fit thin sub tp hp
  have pos := mul_pos small (BranchPairsMargin.positive m tp hp)
  intro a ha
  have near := sub ha
  have old := sub (mem_ball_self pos)
  refine make_tube C mp good pl hp tp ep ?_ ?_ (faces tp hp) (upper tp hp) (thin tp hp).1 fit
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mem_ball.mp ha).le cp.le) pp.le).trans_eq ?_
    unfold c
    field_simp
  intro y hy
  have radial : ‖y‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hy.1
  exact jet _ (ball_subset_ball rs.le near) _ (ball_subset_ball rs.le old)
    y (radial.trans_lt rs)

theorem common (mp : 0 < m) (good : Good u) (pl : 1 ≤ P) :
    ∃ r > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∀ᶠ a in 𝓝 (data u w), Cage P a w.2 r := by
  obtain ⟨r,rp,c,cp,K,_,work⟩ := common_tube mp good pl
  refine ⟨r,rp,?_⟩
  filter_upwards [work] with w stage tp hp
  filter_upwards [ball_mem_nhds (data u w) (mul_pos cp (BranchPairsMargin.positive m tp hp))]
    with a ha
  exact basic (stage tp hp a ha)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakCage
