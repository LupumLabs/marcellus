import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendGuard

/-! # Moving one charge permits a transverse response

No symmetry of the deformed array is used. The original two-axis
inverse bounds the transverse displacement of every zero on the
transfer at a fixed radial spacing.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendSide

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section


variable {m L : ℕ} {u : Idx m → Space} {t h : ℝ}

def moved (u : Idx m → Space) (t : ℝ) (i j : Fin (N m)) (w : ℝ × ℝ × Space) :
    Data (N m) := (p u t,mix (q t w.1) i j w.2.1)

theorem loads (t : ℝ) : Continuous (fun h => q (m := m) t h) := by
  apply continuous_pi
  intro i
  unfold q BranchPairsSource.source
  fun_prop

theorem merge_ct (i j : Fin (N m)) :
    Continuous (fun Q : Fin (N m) → ℝ => merge Q i j) := by
  apply continuous_pi
  intro k
  simp only [merge,RaySignedPlan.add,edge,Fin.sum_univ_one]
  split_ifs <;> fun_prop

theorem shift (u : Idx m → Space) (t : ℝ) (i j : Fin (N m)) :
    Continuous (moved u t i j) := by
  have ct := loads (m := m) t
  have cg := merge_ct i j
  unfold moved mix
  fun_prop

theorem bound (C : Model u L) (mp : 0 < m) (good : Good u) (i j : Fin (N m)) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∃ D > 0,
      ∀ᶠ w : ℝ × ℝ × Space in 𝓝 0,
        0 ≤ w.2.1 → evaluate (moved u t i j w) w.2.2 = 0 → ‖side w.2.2‖ ≤ D*w.2.1 := by
  obtain ⟨r,rp,F⟩ := BranchPairsRayJet.uniform C
  have near : Tendsto (fun t => data u (t,0)) (𝓝 0) (𝓝 (base u)) :=
    (BranchPairsData.close u).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [near.eventually (isOpen_ball.eventually_mem (mem_ball_self rp))]
    with t hy tp
  let H := ‖merge (q t 0) i j - q t 0‖ + 1
  have pos : 0 < H := by unfold H; positivity
  have kp := BranchPairsRayJet.positive C
  refine ⟨cost C*(8*cost C*H),by positivity,?_⟩
  have a : Continuous (fun w : ℝ × ℝ × Space => data u (t,w.1)) :=
    (continuous_const (y := p u t)).prodMk ((loads (m := m) t).comp continuous_fst)
  have b := shift u t i j
  have mb : moved u t i j 0 ∈ ball (base u) r := by simpa [moved,mix,data] using hy
  have c : Continuous (fun w : ℝ × ℝ × Space => ‖merge (q t w.1) i j - q t w.1‖) :=
    (((merge_ct i j).comp ((loads t).comp continuous_fst)).sub
      ((loads t).comp continuous_fst)).norm
  filter_upwards [a.continuousAt.eventually (isOpen_ball.eventually_mem hy),
    b.continuousAt.eventually (isOpen_ball.eventually_mem mb),
    c.continuousAt.eventually (gt_mem_nhds (lt_add_one _)),
    continuous_snd.snd.norm.continuousAt.eventually (gt_mem_nhds (by simpa using rp))]
    with w ha hb hh hy sp zero
  let y := w.2.2
  let s := w.2.1
  have d : dist (moved u t i j w) (data u (t,w.1)) ≤ H*s := by
    rw [moved,data,Prod.dist_eq,dist_self,dist_eq_norm,mix,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg sp,max_eq_right (by positivity),mul_comm s]
    exact mul_le_mul_of_nonneg_right hh.le sp
  have err := F _ hb _ ha _ hy
  rw [zero,show evaluate (data u (t,w.1)) (axial y • Z) = _ from
    BranchPairsAxis.actual good tp.le w.1 (axial y)] at err
  have e := (BranchPairsRayCone.estimate C mp good
    (show 0 ≤ 8*cost C*H*s from by unfold s; positivity)
    (show BranchPairsRayCone.Up (0:Space) by simp [BranchPairsRayCone.Up,axial])
    (err.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left d kp.le).trans_eq (by ring))))).2
  simpa only [norm_zero,mul_zero,zero_add,mul_assoc] using e

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendSide
