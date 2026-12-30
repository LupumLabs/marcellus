import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendAxis
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCommon
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusScale
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakReplay

/-! # One physical zone for the regular, grid and angular debits

The transfer proof allows arbitrary additional open requirements
at the limiting array. Here they are chosen before the bearing,
the start or the donor. The spatial tolerance is small compared
with the smallest grid radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendZone

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open Diagonal RaySurface RayAngle BranchPairsRayWeakWide
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open BranchPairsRayWeakStrip BranchPairsRayWeakRoom BranchPairsRayFocusRealize
open BranchPairsRayFocusScale BranchPairsRayBasin BranchPairsRaySendCommon

set_option autoImplicit false
noncomputable section


variable {m L K e d : ℕ} {u : Idx m → Space} {s γ : ℝ}

/-- Joint conditions used on the same closed zone, including all limiting contacts. -/
structure Fit (e : ℕ) (s : ℝ) (d L K : ℕ) (γ : ℝ) (w : Joint (N m)) : Prop where
  safe : Safe e s d w
  signal : BranchPairsRaySendAxis.Low w.1.1 w.1.2 w.2 L γ
  field : ‖full m w‖ < 1/2
  side : ‖BranchPairsRayJet.side w.2‖ < 1/2
  norm : ‖w.2‖ < threshold (JointTailChord.bits L K)/128

theorem near (mp : 0 < m) (good : Good u) (gp : 0 < γ)
    (ok : ∀ᶠ z in 𝓝 (base u,0), layout e s z) (d L K : ℕ) :
    ∀ᶠ z in 𝓝 (base u,0), Fit e s d L K γ z := by
  have f : ∀ᶠ z in 𝓝 (base u,0), ‖full m z‖ < 1/2 := by
    have eq : full m (base u,0) = 0 := (BranchPairsFrame.root mp good).2
    exact (BranchPairsRaySigned.ct mp good).norm.eventually
      (gt_mem_nhds (show ‖full m (base u,0)‖ < 1/2 by rw [eq,norm_zero]; norm_num))
  have axis : Continuous (fun z : Joint (N m) => ‖side z.2‖) := by
    unfold side axial; fun_prop
  have a : ∀ᶠ z : Joint (N m) in 𝓝 (base u,0), ‖side z.2‖ < 1/2 :=
    axis.continuousAt.eventually (gt_mem_nhds (by norm_num [side,axial]))
  have n : ∀ᶠ z : Joint (N m) in 𝓝 (base u,0),
      ‖z.2‖ < threshold (JointTailChord.bits L K)/128 :=
    continuousAt_snd.norm.eventually (gt_mem_nhds (by
      simpa using div_pos (BranchPairsRayFocusScale.positive (JointTailChord.bits L K))
        (show (0:ℝ) < 128 by norm_num)))
  filter_upwards [ok,BranchPairsRayLow.unsigned mp good (2^d),clear good,f,a,n,
    BranchPairsRaySendAxis.small mp good gp L] with z lo low off ff aa nn sig
  exact ⟨⟨lo,low,off⟩,sig,ff,aa,nn⟩

theorem layout_of {a : Data (N m)} {B R h δ : ℝ}
    (r : Replay (Fit e s d L K γ) a B R h δ) :
    Replay (layout e s) a B R h δ :=
  ⟨r.1,fun y hy => (r.2 y hy).safe.1⟩

theorem thin {a : Data (N m)} {B R h δ : ℝ}
    (r : Replay (Fit e s d L K γ) a B R h δ) :
    Small a.1 (zone m h) (threshold (JointTailChord.bits L K)) := by
  constructor
  · intro y hy
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun i => dist y (a.1 i)
    rw [PolyMax.Resolution.SplitScale.gap,hi]
    exact (r.2 y hy).safe.2.2 i
  intro x hx y hy
  have X : ‖x‖ < threshold (JointTailChord.bits L K)/128 := (r.2 x hx).norm
  have Y : ‖y‖ < threshold (JointTailChord.bits L K)/128 := (r.2 y hy).norm
  exact (dist_le_norm_add_norm x y).trans_lt (by linarith)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendZone
