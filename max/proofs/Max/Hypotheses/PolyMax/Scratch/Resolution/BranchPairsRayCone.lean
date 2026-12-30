import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayJet

/-! # A cone of field directions cannot pay for transverse escape

A field with positive normal component at least one quarter of
its norm is comparable to its axial value at the same height,
up to a controlled perturbation. A negative axial endpoint is
inaccessible, including for a zero field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayCone

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchPairsChart BranchCircleInverse BranchPairsRayJet
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L}

def Up (w : Space) := ‖w‖ ≤ 4 * axial w

theorem scalar {F E D K f δ : ℝ} (kp : 0 < K) (nn : 0 ≤ F) (dp : 0 ≤ δ)
    (side : D ≤ K*(F+E)) (err : E ≤ D/(64*K)+δ/8) (up : F ≤ 4*(f+E)) :
    F ≤ 5*f + δ ∧ D ≤ K*(2*F+δ) := by
  have h : 64*E ≤ F + E + 8*δ := by
    have b := (div_le_div_of_nonneg_right side
      (show 0 ≤ 64*K by positivity))
    rw [show K*(F+E)/(64*K) = (F+E)/64 by field_simp] at b
    linarith only [b,err]
  constructor
  · linarith only [nn,h,up,dp]
  refine side.trans (mul_le_mul_of_nonneg_left ?_ kp.le)
  linarith only [nn,h,dp]

variable (C)

theorem estimate (mp : 0 < m) (good : Good u) {y w : Space} {f δ : ℝ} (dp : 0 ≤ δ)
    (up : Up w)
    (err : ‖w-f • Z-J u (side y)‖ ≤ ‖side y‖/(64*cost C)+δ/8) :
    ‖w‖ ≤ 5*f+δ ∧ ‖side y‖ ≤ cost C*(2*‖w‖+δ) := by
  let e := w-f • Z-J u (side y)
  have diff : C.B (w-e) = side y := by
    unfold e
    rw [map_sub,map_sub,map_sub,map_smul,C.inv.zero,smul_zero,recover C]
    abel
  have low : ‖side y‖ ≤ cost C*(‖w‖+‖e‖) := by
    have hi : ‖C.B‖ ≤ cost C := by unfold cost; linarith [norm_nonneg (slope u)]
    have h := C.B.le_opNorm (w-e)
    rw [diff] at h
    exact h.trans (mul_le_mul hi (norm_sub_le _ _) (norm_nonneg _) (positive C).le)
  have proj : axial e = axial w - f := by
    simp only [axial,e,inner_sub_right,kills mp good,real_inner_smul_right]
    simp [BranchSixData.norm_Z]
  have ceil : ‖w‖ ≤ 4 * (f+‖e‖) := by
    have h := real_inner_le_norm Z e
    rw [BranchSixData.norm_Z,one_mul] at h
    change axial e ≤ _ at h
    unfold Up at up
    linarith
  exact scalar (positive C) (norm_nonneg _) dp low err ceil

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayCone
