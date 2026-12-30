import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusOpen
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusError

/-! # Uniform side selection on the actual physical tube

The half-space estimate is joint in the two small parameters. Its
error is relative to the small transverse scale and is independent
of the substantially larger axial scale. The allowance at the
origin is strict, so the selected array can be perturbed again.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSide

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments
open BranchPairsData BranchPairsDirections BranchPairsRayJet BranchPairsChart
open BranchPairsRayBasin BranchPairsRayFocusGap
open BranchPairsScale (size)
open Filter Topology Metric Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} (C : Model u L) {η K c : ℝ}

theorem face (good : Good u) (ep : 0 < η) (cp : 0 < c) (K : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
    ∀ a ∈ ball (data u w) (c*size m w.1 w.2),
      ‖C.B (evaluate a 0)‖ < η*size m w.1 w.2/16 →
      ∀ y ∈ tube a w.2 (K*size m w.1 w.2), ∀ k : Fin 2,
        0 ≤ ⟪tip u k,C.B (evaluate a y)⟫ → -(η*size m w.1 w.2)/8 ≤ ⟪tip u k,y⟫ := by
  let e := η / (16 * max c K)
  have maxp : 0 < max c K := lt_max_of_lt_left cp
  have pos : 0 < e := by unfold e; positivity
  obtain ⟨r,rp,small⟩ := BranchPairsRayFocusError.small C pos good
  have narrow : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (2*(m:ℝ)+2)*w.2 < r :=
    (continuousAt_const.mul continuousAt_snd).eventually
      (gt_mem_nhds (show (2*(m:ℝ)+2)*(0:ℝ × ℝ).2 < r by simpa using rp))
  filter_upwards [narrow,BranchPairsRobust.nested u rp c,
    (BranchPairsData.close u).eventually (ball_mem_nhds (base u) rp)]
    with w fit sub old tp hp a ha origin y stay k face
  have near : ‖y‖ < r := lt_of_le_of_lt (by simpa [zone] using stay.1) fit
  let d := size m w.1 w.2
  have dp : 0 < d := BranchPairsMargin.positive m tp hp
  have h : max (dist a (data u w)) ‖side y‖ ≤ max c K * d := by
    rw [max_mul_of_nonneg _ _ dp.le]
    exact max_le_max (mem_ball.mp ha).le stay.2.2
  have cap : ‖C.B (evaluate a y - evaluate a 0) - side y‖ ≤ η*d/16 := by
    refine (small _ (sub ha) _ _ tp.le old y near).trans
      ((mul_le_mul_of_nonneg_left h pos.le).trans_eq ?_)
    unfold e
    field_simp
  have bound : ‖C.B (evaluate a y) - side y‖ ≤ η*d/8 := by
    rw [map_sub,sub_right_comm] at cap
    exact (norm_le_norm_sub_add _ (C.B (evaluate a 0))).trans (by linarith only [cap,origin])
  have dot := (abs_real_inner_le_norm (tip u k) _).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  rw [BranchPairsRayFocusGap.unit good,one_mul,inner_sub_right,side,inner_sub_right,
    real_inner_smul_right,real_inner_comm Z _,plane good,mul_zero,sub_zero] at dot
  linarith only [(le_abs_self _).trans dot,face]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSide
