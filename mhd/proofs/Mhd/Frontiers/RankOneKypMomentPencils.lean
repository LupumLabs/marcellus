import Mhd.Frontiers.RankOneKypMomentRigidity

/-! Positivity of the scalar pencils on the zero face. -/

namespace Mhd.RankOneKypMomentRigidity

open Matrix
open scoped MatrixOrder

noncomputable section

variable {p : Point ℝ} {β r t : ℝ}

namespace Point

def M14 (p : Point ℝ) (β r : ℝ) :=
  block (4 * r * (p.Z - p.P) - 1) (2 * r * p.H) (7 / 5 - 4 * r * p.B) p.Z (-p.Y) β

def M23 (p : Point ℝ) (β r t : ℝ) :=
  block (4 * r * p.P - 1) (2 * r * p.K) (7 / 5 - 4 * r * (p.Z - p.B)) (t * p.Z) (-p.Y) β

private theorem psd_block {a b c x y : ℝ} (hb : 0 < β)
    (ha : β * a = x ^ 2) (hd : β * b = y ^ 2) (hc : β * c = x * y) :
    (block a c b x y β).PosSemidef := by
  let z := ![x, y, β]
  have he : block a c b x y β = β⁻¹ • vecMulVec z (star z) := by
    ext i j
    apply mul_left_cancel₀ hb.ne'
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
    fin_cases i <;> fin_cases j <;>
      simp [block, vecMulVec, z, cons_val_two] <;> linarith only [ha, hd, hc]
  rw [he]
  exact (posSemidef_vecMulVec_self_star z).smul (by positivity)

theorem ZeroBlocks.psd (h : p.ZeroBlocks β r t) (hb : 0 < β) :
    (p.M14 β r).PosSemidef ∧ (p.M23 β r t).PosSemidef :=
  ⟨psd_block hb h.top14 h.bot14 h.off14, psd_block hb h.top23 h.bot23 h.off23⟩

end Point

end
end Mhd.RankOneKypMomentRigidity
