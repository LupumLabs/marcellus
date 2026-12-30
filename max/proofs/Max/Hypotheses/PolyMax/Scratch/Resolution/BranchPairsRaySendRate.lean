import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendSide
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendShift

/-! # The signed rate at every zero in a transfer

The first component of the perturbation may be much larger than
the normal signal. A bound on the motion and the vanishing
observer derivative ensure that the normal coefficient nevertheless
retains its strict sign. All roots in the box are tested together.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRate

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff
open BranchPairsRaySendMoment
open BranchPairsRaySendSide BranchPairsRaySendShift

set_option autoImplicit false
noncomputable section


variable {m L : ℕ} {u : Idx m → Space} {i j : Fin (N m)} {t h s σ : ℝ} {y : Space}

def controls (u : Idx m → Space) (t : ℝ) (i j : Fin (N m)) (σ D b : ℝ)
    (w : ℝ × ℝ × Space) :=
  (∀ k, w.2.2 ≠ p u t k) ∧
  (0 ≤ w.2.1 → evaluate (moved u t i j w) w.2.2 = 0 →
    ‖side w.2.2‖ ≤ D*w.2.1 ∧
    σ * amount u t (w.1,axial w.2.2 • Z) ≤ -(b*w.2.1))

theorem jump_ct (good : Good u) (tp : 0 < t) (i j : Fin (N m)) :
    ContinuousAt (jump u t i j) 0 := by
  have c (k) : ContinuousAt (fun v : ℝ × Space => (dist v.2 (p u t k)^3)⁻¹) 0 :=
    ((continuous_snd.dist continuous_const).pow 3).continuousAt.inv₀
      (pow_ne_zero _ (dist_ne_zero.mpr (BranchPairsRaySendMoment.start good tp.le k)))
  exact (((continuous_apply i).comp ((loads t).comp continuous_fst)).continuousAt).mul
    ((c j).sub (c i))

theorem scalar (good : Good u) (nz : axial y ≠ 0)
    (eq : evaluate (moved u t i j (h,s,y)) y = 0) :
    amount u t (h,y) + s * jump u t i j (h,y) = 0 := by
  rw [← change]
  apply (mul_eq_zero.mp (show axial y * mass (p u t) (mix (q t h) i j s) y = 0 from
    (projection good t _ _).symm.trans (by
      rw [show field (p u t) (mix (q t h) i j s) y = 0 from eq,inner_zero_right])))
      |>.resolve_left nz

def Rate (u : Idx m → Space) (t : ℝ) (i j : Fin (N m)) :=
  ∀ σ : ℝ, |σ| = 1 → 0 < σ*jump u t i j 0 →
    ∃ D > 0, ∃ b > 0, ∀ᶠ w in 𝓝 0, axial w.2.2 ≠ 0 → controls u t i j σ D b w

theorem rate (C : Model u L) (mp : 0 < m) (good : Good u) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ i j, Rate u t i j := by
  have bound : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, 0 < t → ∃ D > 0,
      ∀ᶠ w : ℝ × ℝ × Space in 𝓝 0,
        0 ≤ w.2.1 → evaluate (moved u t i j w) w.2.2 = 0 → ‖side w.2.2‖ ≤ D*w.2.1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      BranchPairsRaySendSide.bound C mp good i j
  filter_upwards [bound] with t bd tp i j σ unit up
  obtain ⟨D,dp,side_bound⟩ := bd i j tp
  let b := σ * jump u t i j 0 / 3
  have bp : 0 < b := by unfold b; positivity
  have big : ∀ᶠ v : ℝ × Space in 𝓝 0, 2*b < σ * jump u t i j v :=
    (continuousAt_const.mul (jump_ct good tp i j)).eventually (lt_mem_nhds (by
      change 2*b < σ * jump u t i j 0
      unfold b; linarith only [up]))
  have proj : Tendsto (fun w : ℝ × ℝ × Space => (w.1,w.2.2)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto 0
  have off : ∀ᶠ w : ℝ × ℝ × Space in 𝓝 0, ∀ k, w.2.2 ≠ p u t k :=
    eventually_all.mpr fun k => continuous_snd.snd.continuousAt.eventually_ne
      (BranchPairsRaySendMoment.start good tp.le k)
  refine ⟨D,dp,b,bp,?_⟩
  filter_upwards [side_bound,proj.eventually big,off,
    proj.eventually (small good tp.le (div_pos bp dp))]
    with w drift sign clear little nz
  refine ⟨clear,fun sp eq => ⟨drift sp eq,?_⟩⟩
  have abs : |amount u t (w.1,w.2.2) - amount u t (w.1,axial w.2.2 • Z)| ≤ b*w.2.1 :=
    little.trans ((mul_le_mul_of_nonneg_left (drift sp eq) (by positivity)).trans_eq
      (by field_simp))
  let d := amount u t (w.1,w.2.2) - amount u t (w.1,axial w.2.2 • Z)
  have sub : -(b*w.2.1) ≤ σ*d := neg_le.mp (by
    apply (neg_le_abs _).trans
    rw [abs_mul,unit,one_mul]
    exact abs)
  unfold d at sub
  have inc := mul_le_mul_of_nonneg_left sign.le sp
  have e := congrArg (σ * ·) (scalar good nz eq)
  linarith only [sub,inc,e]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRate
