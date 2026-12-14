import Mhd.Frontiers.RankOneKypGrowthMargins

/-! Common drift, multiplier and displacement penalty at the terminal collision. -/

namespace Mhd.RankOneKypStrictTangent

open Matrix RankOneKypCollisionBase RankOneKypLowerCertificates RankOneKypRecoveryBounds
open RankOneKypJointDual RankOneKypJointDualData RankOneKypJointVariation
open RankOneKypGrowthData RankOneKypGrowthMargins RankOneKypPerspective RankOneKypTraceGap
open scoped MatrixOrder

noncomputable section

def driftAt (r : Root) : Mat4 := ratioVariation (centered r.point) r.A r.B r.W

def multiplier (r : Root) : Mat4 := blockWeight (weights r)

theorem multiplier_margin (r : Root) : (multiplier r - (8 : ℝ) • 1).PosSemidef := by
  have h := (lower_margin r).add upper_margin
  rw [lowerWeight] at h
  convert h using 1
  unfold multiplier
  module

theorem multiplier_pos (r : Root) : (multiplier r).PosDef := by
  simpa using (PosDef.one.smul (show (0 : ℝ) < 8 by norm_num)).add_posSemidef
    (multiplier_margin r)

theorem drift_symm (r : Root) : (driftAt r).IsSymm := by
  have hk : (scaledSkew r.A r.B r.W)ᵀ = -scaledSkew r.A r.B r.W := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaledSkew, cons_val_two, cons_val_three]
  unfold Matrix.IsSymm driftAt ratioVariation RankOneKypJointVariation.commutator
  rw [transpose_smul, transpose_sub, transpose_mul, transpose_mul, hk, (centered_symm r.point).eq,
    Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg]

def restoration (U : Mat4) (t : ℝ) : Mat4 :=
  let H := 1 - (3 / 2 : ℝ) • U
  t⁻¹ • (U * diagonal ![1, 1, 0, 0] * Uᵀ) + (t-1)⁻¹ • (H * lowerProjector * Hᵀ)

theorem pencil_restoration (U : Mat4) (a b W t : ℝ) :
    pencil U a b W t = pencil U a b W (4 / 3) - (4 / 3 - t) • restoration U t := by
  rw [pencil_terminal_eq]
  let H := 1 - (3 / 2 : ℝ) • U
  change drift U a b W + J0 - (terminalPenalty U +
    ((4 / 3 - t) / t) • (U * diagonal ![1, 1, 0, 0] * Uᵀ) +
    ((4 / 3 - t) / (t - 1)) • (H * lowerProjector * Hᵀ)) = _
  unfold H restoration
  simp only [div_eq_mul_inv]
  module

def penalty (r : Root) := restoration (storage r.point) (4 / 3)

theorem penalty_eq (r : Root) :
    penalty r =
      let U := storage r.point
      let H := 1 - (3 / 2 : ℝ) • U
      (3 / 4 : ℝ) • (U * diagonal ![1, 1, 0, 0] * Uᵀ) +
        (3 : ℝ) • (H * lowerProjector * Hᵀ) := by
  norm_num [penalty, restoration]

theorem penalty_psd (r : Root) : (penalty r).PosSemidef := by
  let U := storage r.point
  let H := 1 - (3 / 2 : ℝ) • U
  have hp : (diagonal ![1, 1, 0, 0] : Mat4).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [cons_val_two, cons_val_three]
  simpa only [penalty, restoration, H, U, conjTranspose_eq_transpose_of_trivial] using
    ((hp.mul_mul_conjTranspose_same U).smul (show 0 ≤ (4/3 : ℝ)⁻¹ by norm_num)).add
      ((lowerProjector_posSemidef.mul_mul_conjTranspose_same H).smul
        (show 0 ≤ (4/3 - 1 : ℝ)⁻¹ by norm_num))

end
end Mhd.RankOneKypStrictTangent
